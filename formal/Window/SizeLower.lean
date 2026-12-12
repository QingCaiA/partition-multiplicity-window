import Window.Localization
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# An alternative reduction of conditional localization to Hardy–Ramanujan

We derive a lower bound for the normalizing product from the log series and
the Basel sum. The partition asymptotic is an explicit hypothesis of the last
two results. It has no proof in this file.
-/

open Filter Set Real MeasureTheory Window.Extremes Window.Conditioning Window.Localization
open scoped Topology BigOperators
noncomputable section
namespace Window.SizeLower
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → ℝ} {t : ℝ}

private theorem shifted_basel :
    HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  have h : HasSum (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2)) (Real.pi ^ 2 / 6) := by
    apply (hasSum_nat_add_iff (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)^2) 1).mpr
    simpa using hasSum_zeta_two
  simpa only [Nat.cast_succ] using h

/-- A finite row truncation allows interchange without a double-series assumption. -/
theorem log_product_bound (ht : 0 < t) (s : Finset ℕ) :
    (∑ j ∈ s, -Real.log (1 - q t j)) ≤ (Real.pi ^ 2 / 6) / t := by
  let f (j k : ℕ) := q t j ^ (k+1) / ((k : ℝ) + 1)
  have hs : ∀ j ∈ s, HasSum (f j) (-Real.log (1 - q t j)) := fun j _ =>
    Real.hasSum_pow_div_log_of_abs_lt_one
      (by rw [abs_of_pos (q_pos t j)]; exact q_lt_one ht j)
  refine hasSum_le ?_ (hasSum_sum hs) (shifted_basel.div_const t)
  intro k
  let a := (k : ℝ) + 1
  have ha : 0 < a := by unfold a; positivity
  have heq : ∀ j, f j k = q (t*a) j / a := by
    intro j
    dsimp only [f, a, q]
    rw [← Real.exp_nat_mul, Nat.cast_succ]
    congr 2
    ring
  simp_rw [heq]
  rw [← Finset.sum_div]
  have hg := hasSum_q (mul_pos ht ha)
  have hb := hg.summable.sum_le_tsum s (fun j _ => (q_pos _ _).le)
  rw [hg.tsum_eq] at hb
  have hf : 1 / (Real.exp (t*a) - 1) ≤ 1 / (t*a) := by
    apply div_le_div_of_nonneg_left zero_le_one (mul_pos ht ha)
    linarith [Real.add_one_le_exp (t*a)]
  refine (div_le_div_of_nonneg_right (hb.trans hf) ha.le).trans_eq ?_
  change 1 / (t * a) / a = 1 / a ^ 2 / t
  field_simp
  ring

theorem normalizer_lower (ht : 0 < t) :
    Real.exp (-((Real.pi ^ 2 / 6) / t)) ≤ normalizer t := by
  have hs : Summable (fun j => Real.log (1 - q t j)) := by
    simpa only [sub_eq_add_neg] using
      Real.summable_log_one_add_of_summable (summable_q ht).neg
  apply Real.exp_le_exp.mpr
  apply ge_of_tendsto hs.hasSum.tendsto_sum_nat
  filter_upwards with n
  have h := log_product_bound ht (Finset.range n)
  rw [Finset.sum_neg_distrib] at h
  exact neg_le.mp h

/-- The exact partition coefficient assumption needed below, in ratio form. -/
def HardyRamanujan : Prop :=
  Tendsto (fun n : ℕ => (Fintype.card (Nat.Partition n) : ℝ) /
    (Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) / (4 * (n : ℝ) * Real.sqrt 3)))
    atTop (𝓝 1)

theorem scale_tends_to_zero :
    Tendsto Window.Model.t atTop (𝓝[>] (0 : ℝ)) := by
  have h : Tendsto (fun n : ℕ => Real.sqrt (6 * (n : ℝ))) atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (a^2/6))] with n hn
    change a ^ 2 / 6 ≤ (n : ℝ) at hn
    change a ≤ Real.sqrt (6 * (n : ℝ))
    by_cases hp : 0 ≤ a
    · exact (Real.le_sqrt hp (by positivity)).mpr (by linarith)
    exact (le_of_not_ge hp).trans (Real.sqrt_nonneg _)
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨h.const_div_atTop Real.pi, (eventually_gt_atTop 0).mono fun _ hn => Window.Model.t_pos hn⟩

theorem scale_identity {n : ℕ} (hn : 0 < n) :
    Window.Model.t n ^ 2 * n = Real.pi ^ 2 / 6 := by
  unfold Window.Model.t
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem saddle_exponent {n : ℕ} (hn : 0 < n) :
    Real.pi * Real.sqrt (2 * (n : ℝ) / 3) = 2 * Window.Model.t n * n := by
  have he : Real.sqrt (2 * (n : ℝ) / 3) = Real.sqrt (6 * n) / 3 := by
    have hsq : (Real.sqrt (6 * (n : ℝ)) / 3) ^ 2 = 2 * n / 3 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [← hsq, Real.sqrt_sq (by positivity)]
  rw [he]
  unfold Window.Model.t
  field_simp
  rw [mul_assoc, ← sq, ← Real.sqrt_mul (by norm_num), Real.sq_sqrt (by positivity)]
  ring

/-- HR is an explicit analytic input. No local limit estimate is invoked. -/
theorem size_lower_of_HR (hX : ScaledExponentials μ X) (hHR : HardyRamanujan) :
    ∀ᶠ n : ℕ in atTop, Window.Model.t n ^ 3 ≤
      μ.real (sizeEvent (Window.Model.t n) X n) := by
  have ht0 := (tendsto_nhdsWithin_iff.mp scale_tends_to_zero).1
  have hc : Tendsto (fun n : ℕ =>
      Window.Model.t n * ((Real.pi ^ 2 / 6) * 8 * Real.sqrt 3)) atTop (𝓝 0) := by
    simpa only [zero_mul] using ht0.mul_const ((Real.pi ^ 2 / 6) * 8 * Real.sqrt 3)
  unfold HardyRamanujan at hHR
  filter_upwards [eventually_gt_atTop 0, hc.eventually (gt_mem_nhds zero_lt_one),
    hHR.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))] with n hn hc' hr
  let u := Window.Model.t n
  have hu : 0 < u := Window.Model.t_pos hn
  have hu2 : u ^ 2 * n = Real.pi ^ 2 / 6 := scale_identity hn
  have hnormal : Real.exp (-(u * n)) ≤ normalizer u := by
    have hbal : (Real.pi ^ 2 / 6) / u = u * n := by
      rw [← hu2]
      field_simp
      ring
    simpa only [hbal] using normalizer_lower hu
  have hsmall : u ^ 3 ≤ 1 / (8 * (n : ℝ) * Real.sqrt 3) := by
    rw [le_div_iff₀ (by positivity)]
    change u * ((Real.pi ^ 2 / 6) * 8 * Real.sqrt 3) < 1 at hc'
    rw [← hu2] at hc'
    linarith
  rw [size_mass hX hu]
  refine hsmall.trans ?_
  let N := (Fintype.card (Nat.Partition n) : ℝ)
  have hcount : (1 : ℝ) / 2 * (Real.exp (2*u*n) / (4 * (n : ℝ) * Real.sqrt 3)) ≤ N := by
    rw [saddle_exponent hn] at hr
    exact ((lt_div_iff₀ (by positivity)).mp hr).le
  have hnp := mul_le_mul hcount
    (mul_le_mul_of_nonneg_right hnormal (Real.exp_pos (-u * n)).le)
    (by positivity) (show 0 ≤ N by unfold N; positivity)
  refine le_trans ?_ hnp
  rw [← Real.exp_add, show -(u*n) + -u*n = -(2*u*n) by ring, Real.exp_neg]
  apply le_of_eq
  have he := Real.exp_pos (2*u*n)
  field_simp
  ring

/-- Conditional localization is superpolynomial at the paper scale if the
classical partition-count asymptotic holds. -/
theorem conditional_localization_of_HR (hX : ScaledExponentials μ X)
    (hHR : HardyRamanujan) (a : ℕ) :
    Tendsto (fun n : ℕ =>
      μ.real ({ω | values (row (Window.Model.t n) X) ω ≠
        firstValues (row (Window.Model.t n) X) (cutoff (Window.Model.t n)) ω} ∩
        sizeEvent (Window.Model.t n) X n) /
      μ.real (sizeEvent (Window.Model.t n) X n) / Window.Model.t n ^ a)
      atTop (𝓝 0) := by
  have hu := (localization_limit hX (a+3)).comp scale_tends_to_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)
      (pow_nonneg (Window.Model.t_pos hn).le _)
  · filter_upwards [eventually_gt_atTop 0, size_lower_of_HR hX hHR] with n hn hb
    simp only [Function.comp_apply, pow_add, div_div, mul_comm (Window.Model.t n ^ a)]
    have ht := Window.Model.t_pos hn
    exact (div_le_div_of_nonneg_right
      (measureReal_mono inter_subset_left)
      (mul_nonneg measureReal_nonneg (pow_nonneg ht.le a))).trans
        (div_le_div_of_nonneg_left measureReal_nonneg (by positivity)
          (mul_le_mul_of_nonneg_right hb (pow_nonneg ht.le a)))

end Window.SizeLower
