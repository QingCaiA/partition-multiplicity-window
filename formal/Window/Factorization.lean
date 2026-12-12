import Window.Decouple
import Window.BinCovTransfer
import Window.JointBridge
import Window.Blocks
import Window.BlocksBins

/-! From the predictable-variance limit to the uniform finite population.
The centering displacement is taken in the original uniform law. -/
noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology Classical ENNReal
namespace Window.Full
open UnitModel Fourier Joint

def occ (f : Vague.Test) : BinPhase := fun n S =>
  BinCov.obs n f S - Observable.average n (BinCov.obs n f)

theorem occ_meas (f : Vague.Test) : BinMeas (occ f) :=
  fun n => (BinCov.obs_meas n f).sub_const _

theorem occ_uniform (f : Vague.Test) (n : ℕ) (q : Nat.Partition n) :
    uniformWave (occ f) n q = wave (Model.U (Vague.extendZero f) q) := by
  rw [BinCov.obs_centered]; rfl

theorem occ_prefix (f : Vague.Test) (n : ℕ) (ω : ℕ → ℝ) :
    prefixWave (occ f) n ω =
      wave (Stability.U n f ω - Observable.average n (BinCov.obs n f)) := by
  rw [prefixWave,occ,BinCov.obs_prefix]

theorem gaussian_mart (f : Vague.Test) :
    Tendsto (fun n => ∫ ω, wave (Stability.U n f ω) ∂μ) atTop
      (𝓝 ((exp (-Targets.kernel f f / 2) : ℝ) : ℂ)) := by
  have hx : Tendsto (fun n => Stability.v n f) atTop (𝓝 (Targets.kernel f f)) :=
    BinCov.expected_predictable f
  have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (Real.continuous_exp.continuousAt.tendsto.comp (hx.neg.div_const 2))
  exact (show _ from by simpa [Function.comp_def] using (Stability.mart_char f).add ht)

theorem occupancy_characteristic (f : Vague.Test) :
    Tendsto (fun n => avg n (fun q => wave (Model.U (Vague.extendZero f) q))) atTop
      (𝓝 ((exp (-Targets.kernel f f / 2) : ℝ) : ℂ)) := by
  have hz := (wave_continuous.tendsto _).comp (BinCov.obs_mean f).neg
  have ht : Tendsto (fun n => ∫ ω, prefixWave (occ f) n ω ∂μ) atTop
      (𝓝 ((exp (-Targets.kernel f f / 2) : ℝ) : ℂ)) := by
    have hp := (gaussian_mart f).mul hz
    simp only [Function.comp_apply, neg_zero, show wave 0 = 1 by simp [wave], mul_one] at hp
    refine hp.congr fun n => ?_
    simp_rw [occ_prefix, sub_eq_add_neg, wave_add, integral_mul_const]
  have hb := (bin_wave (occ f) (occ_meas f)).add ht
  rw [zero_add] at hb
  refine hb.congr fun n => ?_
  rw [sub_add_cancel]
  exact congrArg (avg n) (funext (occ_uniform f n))

variable {D r k : ℕ}

def field (x c : Fin D → ℝ) : BinPhase := fun n S =>
  ∑ i, c i * ((Observable.obs n (x i) S).re - (Observable.avgObs n (x i)).re)

theorem field_meas (x c : Fin D → ℝ) : BinMeas (field x c) := by
  intro n
  exact Finset.measurable_sum _ fun i _ => ((Complex.continuous_re.measurable.comp
    (Observable.measurable_bins n (x i))).sub_const _).const_mul _

theorem field_uniform (x c : Fin D → ℝ) (n : ℕ) (q : Nat.Partition n) :
    uniformWave (field x c) n q = analyticSignal x c q :=
  Samples.signal_partition x c n q

theorem field_prefix (x c : Fin D → ℝ) (n : ℕ) (ω : ℕ → ℝ) :
    prefixWave (field x c) n ω =
      wave (Decouple.longA x c n ω - ∑ i, c i * (Observable.avgObs n (x i)).re) := by
  simp only [prefixWave,field,Observable.obs_at_prefix, mul_sub,Finset.sum_sub_distrib,
    Decouple.longA]

theorem factorization (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Fin k → Vague.Test) : Factorization p f := by
  intro d r x c b v
  let h := ∑ i, v i • f i
  let g := field x c
  let y := Blocks.binPhase b
  let l := occ h
  have hal := Decouple.long_gap_of_error x c b h (Blocks.analyticPhase_error x c)
  have hpref : Tendsto (fun n =>
      (∫ ω, prefixWave g n ω * prefixWave y n ω * prefixWave l n ω ∂μ) -
      (∫ ω, prefixWave g n ω ∂μ) * (∫ ω, prefixWave y n ω ∂μ) *
      (∫ ω, prefixWave l n ω ∂μ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at hal ⊢
    refine hal.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have he : prefixWave y n = fun ω => wave (Decouple.longR b n ω) :=
      funext (Blocks.wave_prefix b hn)
    simp only [he,g,l,field_prefix,occ_prefix]
    exact (Decouple.shifted (Decouple.longA x c n) (Decouple.longR b n)
      (Stability.U n h) (∑ i, c i * (Observable.avgObs n (x i)).re)
      (Observable.average n (BinCov.obs n h))).symm
  have ht := bin_factorization g y l (field_meas x c) (Blocks.binPhase_meas b)
    (occ_meas h) hpref
  refine ht.congr fun n => ?_
  have hg : uniformWave g n = analyticSignal x c := funext (field_uniform x c n)
  have hy : uniformWave y n = rankSignal p b := funext (Blocks.wave_partition p b)
  have hl : uniformWave l n = binSignal f v := by
    funext q
    rw [show l = occ (∑ i, v i • f i) from rfl, occ_uniform, BinCov.U_lin]
    rfl
  rw [hg,hy,hl]

end Window.Full
