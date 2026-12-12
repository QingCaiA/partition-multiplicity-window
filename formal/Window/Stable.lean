import Window.MartingaleSteps
import Window.Samples

/-! A quantitative stable characteristic-function estimate. A phase
measurable with respect to the early rows can be inserted in the transform.
Its size does not enter the bound. -/
noncomputable section
open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology Classical
namespace Window.Martingale
open Deletion Localization Predictable Fourier
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {M : ℕ → Ω → ℕ} {s : Finset ℕ} {t : ℝ} {k J : ℕ}
  {A : ℕ → ℕ → Ω → ℝ} {B δ : ℝ} {g : Ω → ℝ}

theorem exp_distance {a b L : ℝ} (ha : a ≤ L) (hb : b ≤ L) :
    |exp a - exp b| ≤ exp L * |a-b| := by
  have h (x y : ℝ) (hx : x ≤ L) : exp x - exp y ≤ exp L * |x-y| := by
    have hm := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
    rw [← exp_add, show x+(y-x) = y by ring] at hm
    refine le_trans (b := exp x * (x-y)) (by linarith) ?_
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos x).le).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx) (abs_nonneg _))
  rw [abs_le]
  have h' := h b a hb
  rw [abs_sub_comm b a] at h'
  exact ⟨by linarith,h a b ha⟩

theorem int_wave (h : GeometricRows μ M t) (hg : Past M k g) :
    Integrable (fun ω => wave (g ω)) μ :=
  (integrable_const (1 : ℝ)).mono' (wave_continuous.measurable.comp
    (hg.meas h)).aestronglyMeasurable (Eventually.of_forall fun _ => (wave_norm _).le)

theorem replace_variance (h : GeometricRows μ M t)
    (ha : ∀ j, ∀ m ∈ s, Past M j (A j m)) (hg : Past M k g)
    (ht : ∀ ω, total M t s A k ω ≤ B) {v : ℝ} (hv : v ≤ B) :
    ‖averagePhase g μ M t s A k - (exp (v/2) : ℂ) *
      ∫ ω, wave (g ω + mart M t s A k ω) ∂μ‖ ≤
    exp (B/2) * ∫ ω, |total M t s A k ω - v| ∂μ := by
  have hsum := hg.add (mart_past t ha k)
  have htot := total_past (t := t) ha k
  have hfi := phase_int h hsum htot
  have hvi : Integrable (fun ω => |total M t s A k ω - v|) μ :=
    ((htot.int h).sub (integrable_const _)).abs
  rw [averagePhase, ← integral_const_mul, ← integral_sub hfi
    ((int_wave h hsum).const_mul _), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hvi.const_mul _) (Eventually.of_forall fun ω => ?_)
  rw [phase, ← sub_mul, norm_mul, wave_norm, mul_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  refine (exp_distance (div_le_div_of_nonneg_right (ht ω) (by norm_num : (0:ℝ) ≤ 2))
    (div_le_div_of_nonneg_right hv (by norm_num))).trans ?_
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (half_le_self (abs_nonneg _)) (exp_pos _).le

theorem beginning (h : GeometricRows μ M t)
    (ha : ∀ j, ∀ m ∈ s, Past M j (A j m)) (hg : Past M k g)
    (ht : ∀ ω, total M t s A k ω ≤ B) (hb : 0 ≤ B)
    (hv : ∀ j < k, ∀ ω, rowVar M t s A j ω ≤ δ^2) :
    ‖averagePhase g μ M t s A k - ∫ ω, wave (g ω) ∂μ‖ ≤
      exp (B/2) * (k * δ^2) + 2 * √(k * δ^2) := by
  let d := mart M t s A k
  have hi : Past M k d := mart_past t ha k
  let H := total M t s A k
  have hh : Past M k H := total_past ha k
  have hnn (ω) : 0 ≤ H ω := Finset.sum_nonneg fun j _ => rowVar_nonneg h s A j ω
  have hV : (∫ ω, H ω ∂μ) ≤ (k:ℝ)*δ^2 := by
    have he (ω) : H ω ≤ (k:ℝ)*δ^2 := by
      have hle : H ω ≤ ∑ _j ∈ Finset.range k, δ^2 :=
        Finset.sum_le_sum fun i hi => hv i (Finset.mem_range.mp hi) ω
      simpa using hle
    simpa using integral_mono (hh.int h) (integrable_const _) he
  have hl := replace_variance h ha hg ht hb
  simp only [zero_div,exp_zero,Complex.ofReal_one,one_mul,sub_zero,
    abs_of_nonneg (hnn _)] at hl
  have hh' : (∫ ω, |H ω| ∂μ) = ∫ ω, H ω ∂μ :=
    integral_congr_ae (Eventually.of_forall fun ω => abs_of_nonneg (hnn ω))
  have hV' : (∫ ω, |d ω| ∂μ) ≤ √((k:ℝ)*δ^2) := by
    have hL := (memLp_two_iff_integrable_sq (hi.meas h).aestronglyMeasurable).mpr (hi.sq.int h)
    have h1 : MemLp (fun ω => |d ω|) 2 μ := hL.norm
    have hn := variance_nonneg (fun ω => |d ω|) μ
    rw [variance_def' h1] at hn
    simp only [Pi.pow_apply,sq_abs] at hn
    apply Real.le_sqrt_of_sq_le
    refine (sub_nonneg.mp hn).trans (le_trans (le_of_eq ?_) hV)
    unfold H d
    rw [expected_total h ha,
      variance_of_integral_eq_zero ((mart_past t ha k).meas h).aemeasurable (mart_mean h ha k)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∫ ω, wave (g ω + d ω) ∂μ) _).trans
    (add_le_add (hl.trans ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (hh'.trans_le hV) (exp_pos _).le
  rw [← integral_sub (int_wave h (hg.add hi)) (int_wave h hg)]
  refine (norm_integral_le_of_norm_le ((hi.int h).abs.const_mul 2) ?_).trans ?_
  · filter_upwards with ω
    simpa only [add_sub_cancel_left,Real.norm_eq_abs] using
      Samples.wave_lipschitz (g ω + d ω) (g ω)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hV' (by norm_num)

theorem stable (h : GeometricRows μ M t)
    (ha : ∀ j, ∀ m ∈ s, Past M j (A j m)) (hg : Past M k g) (hk : k ≤ J)
    (hb : 0 ≤ B) (hd : 0 ≤ δ) (h1 : δ ≤ 1)
    (ht : ∀ ω, total M t s A J ω ≤ B)
    (hx : ∀ j < J, ∀ ω, |jump M t j s (A j) ω| ≤ δ)
    (hy : ∀ j < J, ∀ ω, rowVar M t s A j ω ≤ δ^2) :
    let Y := total M t s A J
    let v := ∫ ω, Y ω ∂μ
    ‖(∫ ω, wave (g ω + mart M t s A J ω) ∂μ) -
      (exp (-v/2):ℂ) * ∫ ω, wave (g ω) ∂μ‖ ≤
      exp (B/2) * (∫ ω, |Y ω - v| ∂μ) + exp (B/2)*(5*δ)*B +
        (exp (B/2) * (k * δ^2) + 2 * √(k * δ^2)) := by
  intro Y v
  have hv : 0 ≤ v := integral_nonneg fun ω =>
    Finset.sum_nonneg fun j _ => rowVar_nonneg h s A j ω
  have hv' : v ≤ B := by
    simpa using integral_mono ((total_past ha J).int h) (integrable_const B) ht
  have hb' (ω : Ω) : total M t s A k ω ≤ B :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      (fun i _ _ => rowVar_nonneg h s A i ω)) (ht ω)
  have h₂ := compensated hg hk h ha hd h1 ht hx hy
  have h₁ := replace_variance h ha (hg.mono hk) ht hv'
  have h₃ := beginning h ha hg hb' hb (fun i hi => hy i (hi.trans_le hk))
  let Z := ∫ ω, wave (g ω + mart M t s A J ω) ∂μ
  let W := ∫ ω, wave (g ω) ∂μ
  have he : Z - (exp (-v/2):ℂ) * W =
      (exp (-v/2):ℂ) * ((exp (v/2):ℂ) * Z - W) := by
    rw [mul_sub,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,
      show -v/2+v/2 = 0 by ring, exp_zero,Complex.ofReal_one,one_mul]
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  refine (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr (by linarith))).trans ?_
  refine (norm_sub_le_norm_sub_add_norm_sub _ (averagePhase g μ M t s A k) _).trans
    (add_le_add ?_ h₃)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (averagePhase g μ M t s A J) _).trans
    (add_le_add ?_ h₂)
  rw [norm_sub_rev]
  exact h₁

end Window.Martingale
