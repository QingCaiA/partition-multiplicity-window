import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The logarithmic Riemann sum in equation (5)

The nodes decrease from 1 to 1/2. Clipping the last node at 1/2 keeps every
cell in the continuity interval. Its width is bounded above by the corresponding
harmonic weight. The total excess of the weights is at most 1/H.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology Interval

namespace Window.Harmonic

def cutoff (H : ℝ) : ℕ := ⌊Real.exp (H / 2)⌋₊

private def node (H : ℝ) (j : ℕ) := max (1 / 2 : ℝ) (1 - Real.log j / H)
private def weight (H : ℝ) (j : ℕ) : ℝ := (j : ℝ)⁻¹ / H
private def width (H : ℝ) (j : ℕ) : ℝ := node H j - node H (j+1)

private theorem log_step {j : ℕ} (hj : 1 ≤ j) :
    Real.log (j+1 : ℕ) - Real.log j ≤ (j : ℝ)⁻¹ := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast (show 0 < j from hj)
  have hs : (0 : ℝ) < ((j+1 : ℕ) : ℝ) := by positivity
  rw [← Real.log_div hs.ne' hj'.ne']
  refine le_trans (Real.log_le_sub_one_of_pos (div_pos hs hj')) ?_
  rw [Nat.cast_add, Nat.cast_one]
  exact le_of_eq (by field_simp)

private theorem node_eq {H : ℝ} (hH : 0 < H) {j : ℕ} (hj : 1 ≤ j)
    (hjk : j ≤ cutoff H) : node H j = 1 - Real.log j / H := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast (show 0 < j from hj)
  have hle : (j : ℝ) ≤ Real.exp (H / 2) :=
    le_trans (Nat.cast_le.mpr hjk) (Nat.floor_le (Real.exp_pos _).le)
  have hl : Real.log j / H ≤ 1 / 2 := by
    rw [div_le_iff₀ hH]
    linarith [(Real.log_le_iff_le_exp hj').mpr hle]
  exact max_eq_right (by linarith)

private theorem node_one (H : ℝ) : node H 1 = 1 := by
  norm_num [node]

private theorem node_last {H : ℝ} (hH : 0 < H) : node H (cutoff H+1) = 1 / 2 := by
  have h : Real.exp (H / 2) < ((cutoff H + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hl := Real.log_le_log (Real.exp_pos _) h.le
  rw [Real.log_exp] at hl
  apply max_eq_left
  have ht : (1 : ℝ) / 2 ≤ Real.log (cutoff H+1 : ℕ) / H := by
    rw [le_div_iff₀ hH]
    linarith
  linarith

private theorem cell_bounds {H : ℝ} (hH : 0 < H) {j : ℕ}
    (hj : j ∈ Finset.Ico 1 (cutoff H+1)) :
    1 / 2 ≤ node H (j+1) ∧ node H (j+1) ≤ node H j ∧ node H j ≤ 1 ∧
    width H j ≤ weight H j ∧ weight H j ≤ 1 / H := by
  obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hj
  have h2' := Nat.le_of_lt_succ h2
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have hpos : (0 : ℝ) < j := lt_of_lt_of_le zero_lt_one hj1
  have hmono : Real.log j ≤ Real.log (j+1 : ℕ) :=
    Real.log_le_log hpos (Nat.cast_le.mpr (Nat.le_succ j))
  refine ⟨le_max_left _ _, max_le_max le_rfl
    (sub_le_sub_left (div_le_div_of_nonneg_right hmono hH.le) _), ?_, ?_, ?_⟩
  · rw [node_eq hH h1 h2']
    exact sub_le_self _ (div_nonneg (Real.log_nonneg hj1) hH.le)
  · unfold width weight
    rw [node_eq hH h1 h2']
    refine le_trans (sub_le_sub_left (le_max_right _ _) _) ?_
    rw [sub_sub_sub_cancel_left, ← sub_div]
    exact div_le_div_of_nonneg_right (log_step h1) hH.le
  · exact div_le_div_of_nonneg_right (inv_le_one_of_one_le₀ hj1) hH.le

private theorem total_width {H : ℝ} (hH : 0 < H) :
    ∑ j ∈ Finset.Ico 1 (cutoff H+1), width H j = 1 / 2 := by
  have hs := Finset.sum_Ico_sub (node H) (show 1 ≤ cutoff H + 1 from Nat.succ_pos _)
  simp only [Finset.sum_sub_distrib, node_last hH, node_one] at hs
  unfold width
  rw [Finset.sum_sub_distrib]
  linarith

private theorem total_weight {H : ℝ} (hH : 0 < H) :
    ∑ j ∈ Finset.Ico 1 (cutoff H+1), weight H j ≤ 1 / H + 1 / 2 := by
  have hsum := harmonic_floor_le_one_add_log (Real.exp (H / 2))
    (Real.one_le_exp_iff.mpr (by positivity))
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
    Real.log_exp] at hsum
  unfold weight
  rw [← Finset.sum_div, Nat.Ico_succ_right]
  refine (div_le_div_of_nonneg_right hsum hH.le).trans ?_
  rw [add_div, div_right_comm H 2 H, div_self hH.ne']

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem cell_error {h : ℝ → E} {x y w B η : ℝ}
    (hxy : y ≤ x) (hw : x - y ≤ w) (hb : ‖h x‖ ≤ B)
    (hint : IntervalIntegrable h volume y x)
    (hosc : ∀ u ∈ Icc y x, ‖h x - h u‖ ≤ η) :
    ‖w • h x - ∫ u in y..x, h u‖ ≤ B * (w - (x-y)) + η * (x-y) := by
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := y) (b := x) (C := η) (f := fun u => h x - h u) (by
      rw [uIoc_of_le hxy]
      exact fun u hu => hosc u (Ioc_subset_Icc_self hu))
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
    intervalIntegral.integral_const, abs_of_nonneg (sub_nonneg.mpr hxy)] at he
  refine le_trans (norm_sub_le_norm_sub_add_norm_sub _ ((x-y) • h x) _) ?_
  refine add_le_add ?_ he
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hw), mul_comm]
  exact mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hw)

omit [CompleteSpace E] in
private theorem sum_integral {h : ℝ → E} {H : ℝ} (hH : 0 < H)
    (hint : ∀ j ∈ Finset.Ico 1 (cutoff H + 1),
      IntervalIntegrable h volume (node H (j+1)) (node H j)) :
    (∑ j ∈ Finset.Ico 1 (cutoff H+1), ∫ u in node H (j+1)..node H j, h u) =
      ∫ u in (1/2 : ℝ)..1, h u := by
  apply neg_injective
  rw [← Finset.sum_neg_distrib]
  simp_rw [← intervalIntegral.integral_symm]
  rw [intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a := node H) (Nat.succ_pos (cutoff H))
    (fun j hj => (hint j (Finset.mem_Ico.mpr hj)).symm), node_one, node_last hH]

/-- The discrete approximation in equation (5), using the exact endpoints of the paper. -/
def logSum (h : ℝ → E) (H : ℝ) :=
  ∑ j ∈ Finset.Icc 1 (cutoff H),
    ((j : ℝ)⁻¹ / H) • h (1 - Real.log j / H)

/-- A finite-parameter error bound. The oscillation tolerance is needed only
on pairs at distance at most 1/H inside the given interval. -/
theorem logSum_error {h : ℝ → E} (hc : ContinuousOn h (Icc (1/2 : ℝ) 1))
    {H B η : ℝ} (hH : 0 < H) (hB : ∀ x ∈ Icc (1/2 : ℝ) 1, ‖h x‖ ≤ B)
    (hosc : ∀ x ∈ Icc (1/2 : ℝ) 1, ∀ y ∈ Icc (1/2 : ℝ) 1,
      dist x y ≤ 1 / H → ‖h x - h y‖ ≤ η) :
    ‖logSum h H - ∫ x in (1/2 : ℝ)..1, h x‖ ≤ B / H + η / 2 := by
  have hB0 : 0 ≤ B := (norm_nonneg (h 1)).trans (hB 1 ⟨by norm_num, le_rfl⟩)
  have hint : ∀ j ∈ Finset.Ico 1 (cutoff H+1),
      IntervalIntegrable h volume (node H (j+1)) (node H j) := by
    intro j hj
    obtain ⟨hl,hm,hu,-⟩ := cell_bounds hH hj
    exact (hc.mono (Icc_subset_Icc hl hu)).intervalIntegrable_of_Icc hm
  have heq : logSum h H = ∑ j ∈ Finset.Ico 1 (cutoff H+1),
      (weight H j) • h (node H j) := by
    rw [Nat.Ico_succ_right]
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hj1,hj2⟩ := Finset.mem_Icc.mp hj
    rw [node_eq hH hj1 hj2]
    rfl
  rw [heq, ← sum_integral hH hint, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.Ico 1 (cutoff H+1),
        (B * (weight H j - width H j) + η * width H j) := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hl,hm,hu,hw,hw'⟩ := cell_bounds hH hj
      have hx : node H j ∈ Icc (1/2 : ℝ) 1 := ⟨hl.trans hm, hu⟩
      refine cell_error hm hw (hB _ hx) (hint j hj) ?_
      intro u hu'
      apply hosc _ hx _ (Icc_subset_Icc hl hu hu')
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu'.2)]
      exact (sub_le_sub_left hu'.1 _).trans (hw.trans hw')
    _ ≤ B / H + η / 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_sub_distrib, total_width hH]
      have hw := mul_le_mul_of_nonneg_left (total_weight hH) hB0
      simp only [div_eq_mul_inv] at hw ⊢
      linarith

/-- Equation (5). This also covers complex-valued tests, with scalar weights in ℝ. -/
theorem tendsto_logSum {h : ℝ → E} (hc : ContinuousOn h (Icc (1/2 : ℝ) 1)) :
    Tendsto (logSum h) atTop (𝓝 (∫ x in (1/2 : ℝ)..1, h x)) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) η hη
  have hlim (c : ℝ) : Tendsto (fun H : ℝ => c / H) atTop (𝓝 0) :=
    tendsto_id.const_div_atTop c
  filter_upwards [eventually_gt_atTop (0 : ℝ), (hlim 1).eventually (gt_mem_nhds hδ),
    (hlim B).eventually (gt_mem_nhds (half_pos hη))] with H hH hmesh htail
  change B / H < η / 2 at htail
  change 1 / H < δ at hmesh
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (logSum_error (η := η) hc hH hB ?_) (by linarith)
  intro x hx y hy hd
  rw [← dist_eq_norm]
  exact (hmod x hx y hy (lt_of_le_of_lt hd hmesh)).le

end Window.Harmonic
