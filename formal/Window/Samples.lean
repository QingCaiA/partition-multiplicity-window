import Window.Centering
import Window.LimitGaussian
import Window.PartitionTests

/-! Characteristic functions at the actual, uniformly sampled partitions.
The recentering is done with the uniform mean. Bounded test transfer on
occupied sets and the separate mean estimate are both needed. -/
noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology Classical
namespace Window.Samples
open UnitModel Model RankWeak BinTransfer Observable Estimates Fourier
variable {d : ℕ}

private theorem scalar_comparison (f : ℕ → Set ℕ → ℝ) (hb : ∀ n S, ‖f n S‖ ≤ 1)
    (hm : ∀ n, Measurable (fun ω => f n (RankWeak.bins E n ω))) :
    Tendsto (fun n => Observable.average n (f n) - ∫ ω, f n (prefixBins E n ω) ∂μ) atTop (𝓝 0) := by
  have ha := Fourier.bin_comparison f ⟨1,hb⟩ hm
  have he : Tendsto (fun n => (∫ ω, f n (RankWeak.bins E n ω) ∂μ) -
      ∫ ω, f n (prefixBins E n ω) ∂μ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun n => μ.real (exceptional n) * (2 * 1)) atTop (𝓝 0) := by
      simpa only [pow_zero,div_one,zero_mul] using
        (BinTransfer.local_small unit_rows 0).mul_const (2*1)
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun n => diff_bound (hb n) (hm n) (prefix_meas unit_rows n (f n))) hlim
  simpa only [sub_add_sub_cancel,zero_add,Observable.average] using ha.add he

def signal (x c : Fin d → ℝ) (n : ℕ) (S : Set ℕ) :=
  wave (∑ i, c i * ((obs n (x i) S).re - (avgObs n (x i)).re))

def actual (x c : Fin d → ℝ) (n : ℕ) :=
  (∑ q : Nat.Partition n, wave (∑ i, c i * (X q (x i : ℂ)).re)) /
    (Fintype.card (Nat.Partition n) : ℂ)

def onRows (x c : Fin d → ℝ) (n : ℕ) :=
  ∫ ω, signal x c n (prefixBins E n ω) ∂μ

theorem signal_partition (x c : Fin d → ℝ) (n : ℕ) (q : Nat.Partition n) :
    signal x c n (occupied q) = wave (∑ i, c i * (X q (x i:ℂ)).re) := by
  simp_rw [signal, centered_obs, Complex.sub_re]

theorem bin_transfer (x c : Fin d → ℝ) :
    Tendsto (fun n => actual x c n - onRows x c n) atTop (𝓝 0) := by
  have hb (n : ℕ) (S) : ‖signal x c n S‖ = 1 := wave_norm _
  have hm (n : ℕ) : Measurable (fun ω => signal x c n (RankWeak.bins E n ω)) := by
    refine wave_continuous.measurable.comp (Finset.measurable_sum _ fun i _ => ?_)
    exact ((Complex.continuous_re.measurable.comp (measurable_bins n (x i))).sub
      measurable_const).const_mul _
  have hmp (n : ℕ) : Measurable (fun ω => signal x c n (prefixBins E n ω)) := by
    refine wave_continuous.measurable.comp (Finset.measurable_sum _ fun i _ => ?_)
    have h : Measurable (fun ω => (obs n (x i) (prefixBins E n ω)).re) :=
      prefix_meas unit_rows _ (fun S => (obs n (x i) S).re)
    exact (h.sub measurable_const).const_mul _
  have hi (n : ℕ) : Integrable (fun ω => signal x c n (prefixBins E n ω)) μ :=
    (integrable_const (1:ℝ)).mono' (hmp n).aestronglyMeasurable
      (Eventually.of_forall fun ω => (hb _ _).le)
  have hr := scalar_comparison (fun n S => (signal x c n S).re)
    (fun n S => (Complex.abs_re_le_norm _).trans_eq (hb n S))
    (fun n => Complex.continuous_re.measurable.comp (hm n))
  have hj := scalar_comparison (fun n S => (signal x c n S).im)
    (fun n S => (Complex.abs_im_le_norm _).trans_eq (hb n S))
    (fun n => Complex.continuous_im.measurable.comp (hm n))
  have ht := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hj).mul_const Complex.I)
  rw [Complex.ofReal_zero, zero_mul, add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  have he : actual x c n =
      (∑ q : Nat.Partition n, signal x c n (occupied q)) / (Fintype.card (Nat.Partition n) : ℂ) := by
    simp_rw [signal_partition]; rfl
  have hre : (onRows x c n).re = ∫ ω, (signal x c n (prefixBins E n ω)).re ∂μ :=
    (integral_re (hi n)).symm
  have him : (onRows x c n).im = ∫ ω, (signal x c n (prefixBins E n ω)).im ∂μ :=
    (integral_im (hi n)).symm
  simp only [Function.comp_apply, ← hre, ← him]
  apply Complex.ext <;>
    simp [he, Observable.average, ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.div_ofReal_im,
      Complex.re_sum, Complex.im_sum]

theorem wave_lipschitz (u v : ℝ) : ‖wave u - wave v‖ ≤ 2 * ‖u-v‖ := by
  have h : wave u - wave v = (wave (u-v) - 1) * wave v := by
    rw [sub_mul, one_mul, ← wave_add, sub_add_cancel]
  by_cases hd : ‖u-v‖ ≤ 1
  · rw [h, norm_mul, wave_norm, mul_one]
    have hx : ‖((u-v:ℝ):ℂ) * Complex.I‖ = ‖u-v‖ := by
      rw [norm_mul, Complex.norm_I, Complex.norm_real, mul_one]
    exact (Complex.norm_exp_sub_one_le (hx.trans_le hd)).trans_eq (by rw [hx])
  · apply (norm_sub_le _ _).trans
    rw [wave_norm, wave_norm]
    linarith

def prefixChar (x c : Fin d → ℝ) (n : ℕ) :=
  ∫ ω, wave (∑ i, c i * projected n (x i) ω) ∂μ

theorem recenter (x c : Fin d → ℝ) :
    Tendsto (fun n => wave (-(∑ i, c i * (avgObs n (x i)).re))) atTop (𝓝 1) ∧
      ∀ n, onRows x c n = prefixChar x c n * wave (-(∑ i, c i * (avgObs n (x i)).re)) := by
  constructor
  · have he : Tendsto (fun n => -(∑ i, c i * (avgObs n (x i)).re)) atTop (𝓝 0) := by
      simpa using (tendsto_finset_sum Finset.univ
        (fun (i : Fin d) _ => (mean_difference (x i)).const_mul (c i))).neg
    simpa [Function.comp_def, show wave 0 = 1 by simp [wave]] using
      (wave_continuous.tendsto _).comp he
  intro n
  rw [onRows, prefixChar, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [signal, obs_at_prefix, projected, mul_sub, Finset.sum_sub_distrib,
    ← wave_add]
  rw [sub_eq_add_neg]

end Window.Samples
