import Window.JointData
import Window.TestTransfer

/-!
# Transfer of bounded joint Fourier tests

Each phase may vary with the partition size. The only measurability input
concerns the full row set. A sum of three phases transfers the triple product
without any independence assumption in the transfer step itself.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Window.Joint
open UnitModel Model BinTransfer Observable Fourier

abbrev BinPhase := ℕ → Set ℕ → ℝ

def BinMeas (g : BinPhase) := ∀ n, Measurable (fun ω => g n (RankWeak.bins E n ω))

def prefixWave (g : BinPhase) (n : ℕ) (ω : ℕ → ℝ) := wave (g n (prefixBins E n ω))

def uniformWave (g : BinPhase) (n : ℕ) (q : Nat.Partition n) := wave (g n (occupied q))

private theorem scalar (f : BinPhase) (hb : ∀ n S, ‖f n S‖ ≤ 1) (hm : BinMeas f) :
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

theorem prefixWave_integrable (g : BinPhase) (n : ℕ) : Integrable (prefixWave g n) μ :=
  (integrable_const (1:ℝ)).mono'
    (wave_continuous.measurable.comp (prefix_meas unit_rows n (g n))).aestronglyMeasurable
    (Eventually.of_forall fun _ => (wave_norm _).le)

theorem bin_wave (g : BinPhase) (hg : BinMeas g) :
    Tendsto (fun n => avg n (uniformWave g n) - ∫ ω, prefixWave g n ω ∂μ) atTop (𝓝 0) := by
  have hr := scalar (fun n S => (wave (g n S)).re)
    (fun n S => (Complex.abs_re_le_norm _).trans_eq (wave_norm _))
    (fun n => Complex.continuous_re.measurable.comp (wave_continuous.measurable.comp (hg n)))
  have hi := scalar (fun n S => (wave (g n S)).im)
    (fun n S => (Complex.abs_im_le_norm _).trans_eq (wave_norm _))
    (fun n => Complex.continuous_im.measurable.comp (wave_continuous.measurable.comp (hg n)))
  have ht := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hi).mul_const Complex.I)
  rw [Complex.ofReal_zero, zero_mul, add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  have hre : (∫ ω, prefixWave g n ω ∂μ).re =
      ∫ ω, (wave (g n (prefixBins E n ω))).re ∂μ :=
    (integral_re (prefixWave_integrable g n)).symm
  have him : (∫ ω, prefixWave g n ω ∂μ).im =
      ∫ ω, (wave (g n (prefixBins E n ω))).im ∂μ :=
    (integral_im (prefixWave_integrable g n)).symm
  simp only [Function.comp_apply, ← hre, ← him]
  apply Complex.ext <;>
    simp [avg,uniformWave,Observable.average,← Complex.ofReal_natCast,Complex.div_ofReal_re,
      Complex.div_ofReal_im,Complex.re_sum,Complex.im_sum]

theorem uniform_norm (g : BinPhase) (n : ℕ) : ‖avg n (uniformWave g n)‖ ≤ 1 := by
  have hp : 0 < (Fintype.card (Nat.Partition n):ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Nat.Partition n))
  rw [avg, norm_div, Complex.norm_natCast, div_le_iff₀ hp, one_mul]
  exact (norm_sum_le _ _).trans_eq (by simp [uniformWave])

theorem prefix_norm (g : BinPhase) (n : ℕ) : ‖∫ ω, prefixWave g n ω ∂μ‖ ≤ 1 := by
  simpa using norm_integral_le_of_norm_le_const (f := prefixWave g n) (μ := μ)
    (C := 1) (Eventually.of_forall fun _ => (wave_norm _).le)

theorem pair_error {a b A B : ℕ → ℂ}
    (ha : ∀ n, ‖a n‖ ≤ 1) (hB : ∀ n, ‖B n‖ ≤ 1)
    (h1 : Tendsto (fun n => a n - A n) atTop (𝓝 0))
    (h2 : Tendsto (fun n => b n - B n) atTop (𝓝 0)) :
    Tendsto (fun n => a n * b n - A n * B n) atTop (𝓝 0) := by
  have h := h2.norm.add h1.norm
  rw [norm_zero, add_zero] at h
  apply squeeze_zero_norm' _ h
  refine Eventually.of_forall fun n => ?_
  rw [show a n * b n - A n * B n = a n * (b n - B n) + (a n - A n) * B n by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha n)
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hB n)

theorem bin_factorization (g h l : BinPhase) (hg : BinMeas g) (hh : BinMeas h) (hl : BinMeas l)
    (hfac : Tendsto (fun n =>
      (∫ ω, prefixWave g n ω * prefixWave h n ω * prefixWave l n ω ∂μ) -
      (∫ ω, prefixWave g n ω ∂μ) * (∫ ω, prefixWave h n ω ∂μ) *
      (∫ ω, prefixWave l n ω ∂μ)) atTop (𝓝 0)) :
    Tendsto (fun n =>
      avg n (fun q => uniformWave g n q * uniformWave h n q * uniformWave l n q) -
      avg n (uniformWave g n) * avg n (uniformWave h n) * avg n (uniformWave l n))
      atTop (𝓝 0) := by
  have hall := bin_wave (fun n S => g n S + h n S + l n S)
    (fun n => ((hg n).add (hh n)).add (hl n))
  have hpair := pair_error (uniform_norm g) (prefix_norm h) (bin_wave g hg) (bin_wave h hh)
  have hprod := pair_error (fun n => (norm_mul _ _).trans_le
    (mul_le_one₀ (uniform_norm g n) (norm_nonneg _) (uniform_norm h n)))
    (prefix_norm l) hpair (bin_wave l hl)
  have hz := (hall.add hfac).sub hprod
  rw [zero_add, sub_zero] at hz
  refine hz.congr' (Eventually.of_forall fun n => ?_)
  have he : uniformWave (fun n S => g n S + h n S + l n S) n =
      fun q => uniformWave g n q * uniformWave h n q * uniformWave l n q := by
    funext q
    simp only [uniformWave, wave_add]
  simp only [he, prefixWave, wave_add, sub_add_sub_cancel]
  ring

end Window.Joint
