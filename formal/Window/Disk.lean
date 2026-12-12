import Window.Derivatives
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Disk control for random entire functions

We prove the estimate used in equation (3) by integrating the holomorphic
square around the circle of radius R+1. This allows R+1 in place of (R+1)².
The probability space need not be finite. Joint measurability on the circle
follows from measurable point evaluations and continuous sample paths.
-/

noncomputable section
open Filter MeasureTheory Metric Set Complex
open scoped Topology Real Window.Derivatives
namespace Window.Disk

open Window.Derivatives

local instance (R : ℝ) : CompactSpace (↥(closedBall (0 : ℂ) R)) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

/-- Supremum norm on the closed disk centered at the origin. -/
def diskNorm (R : ℝ) (f : Entire) : ℝ :=
  ‖f.val.restrict (closedBall (0 : ℂ) R)‖

theorem continuous_diskNorm (R : ℝ) : Continuous (diskNorm R) :=
  ((ContinuousMap.continuous_restrict (closedBall (0 : ℂ) R)).comp
    (continuous_subtype_val (p := fun f : C(ℂ,ℂ) => Differentiable ℂ f))).norm

theorem diskNorm_eq_max {R : ℝ} (hR : 0 ≤ R) (f : Entire) :
    ∃ z ∈ closedBall (0 : ℂ) R, diskNorm R f = ‖f.val z‖ := by
  obtain ⟨z,hz,hmax⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn
    ⟨0, mem_closedBall_self hR⟩ f.val.continuous.norm.continuousOn
  exact ⟨z,hz,le_antisymm
    ((ContinuousMap.norm_le (f.val.restrict (closedBall (0 : ℂ) R)) (norm_nonneg _)).mpr
      fun x => hmax x.property)
    (ContinuousMap.norm_coe_le_norm (f.val.restrict (closedBall (0 : ℂ) R)) ⟨z,hz⟩)⟩

private def arc (R : ℝ) (θ : ℝ) := circleMap 0 (R+1) θ

private theorem on_circle {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) :
    arc R θ ∈ sphere (0 : ℂ) (R+1) :=
  circleMap_mem_sphere _ (by linarith) _

private theorem separation {R : ℝ} {z w : ℂ} (hz : z ∈ closedBall (0 : ℂ) R)
    (hw : w ∈ sphere (0 : ℂ) (R+1)) : 1 ≤ ‖w-z‖ := by
  have h₁ := mem_closedBall_zero_iff.mp hz
  have h₂ := mem_sphere_zero_iff_norm.mp hw
  linarith [norm_sub_norm_le w z]

private def angleLaw : Measure ℝ := volume.restrict (Icc 0 (2 * π))

private instance : IsFiniteMeasure angleLaw := by
  unfold angleLaw
  infer_instance

/-- Cauchy's formula applied to the square. -/
theorem circle_bound {R : ℝ} (hR : 0 ≤ R) (f : Entire) :
    2 * π * diskNorm R f ^ 2 ≤
      (R+1) * ∫ θ in Icc 0 (2 * π), ‖f.val (circleMap 0 (R+1) θ)‖ ^ 2 := by
  obtain ⟨z,hz,hmax⟩ := diskNorm_eq_max hR f
  let g := fun w : ℂ => (w-z)⁻¹ • (f.val w)^2
  have hR' : 0 ≤ R+1 := by linarith
  have hg : ContinuousOn g (sphere 0 (R+1)) := by
    have hi : ContinuousOn (fun w : ℂ => (w-z)⁻¹) (sphere 0 (R+1)) := by
      apply (continuous_id'.sub continuous_const).continuousOn.inv₀
      intro w hw hn
      have e := separation hz hw
      rw [hn,norm_zero] at e
      exact not_le_of_gt zero_lt_one e
    exact hi.smul (f.val.continuous.pow 2).continuousOn
  have hz' : z ∈ ball (0 : ℂ) (R+1) :=
    mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by linarith))
  have hval : (∮ w in C(0, R+1), g w) = (2 * π * I : ℂ) • (f.val z)^2 :=
    (f.property.pow 2).differentiableOn.circleIntegral_sub_inv_smul hz'
  have hn : 2 * π * diskNorm R f ^ 2 = ‖∮ w in C(0, R+1), g w‖ := by
    rw [hmax,hval]
    simp [norm_smul, norm_pow, _root_.abs_of_pos Real.pi_pos]
  let u := fun θ => deriv (circleMap 0 (R+1)) θ • g (arc R θ)
  have hu : Integrable u angleLaw :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le Real.two_pi_pos.le).mp
      ((hg.circleIntegrable hR').out)
  have hv : Integrable (fun θ => ‖f.val (arc R θ)‖ ^ 2) angleLaw :=
    ((f.val.continuous.comp (continuous_circleMap _ _)).norm.pow 2).integrableOn_Icc
  rw [hn,circleIntegral_def_Icc, ← integral_const_mul]
  refine (norm_integral_le_integral_norm u).trans (integral_mono hu.norm (hv.const_mul (R+1)) ?_)
  intro θ
  change ‖deriv (circleMap 0 (R+1)) θ • ((arc R θ-z)⁻¹ • (f.val (arc R θ))^2)‖ ≤
    (R+1) * ‖f.val (arc R θ)‖ ^ 2
  rw [norm_smul, deriv_circleMap, norm_mul, norm_I, mul_one, norm_circleMap_zero,
    abs_of_nonneg hR', norm_smul, norm_inv, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ (separation hz (on_circle hR θ))))
    hR'

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]

/-- Stronger circle version of (3). No common maximizer for the sample paths is needed. -/
theorem random_disk_bound {R B : ℝ} (hR : 0 ≤ R) {F : Ω → Entire} (hF : Measurable F)
    (hB : ∀ z ∈ sphere (0 : ℂ) (R+1),
      Integrable (fun ω => ‖(F ω).val z‖ ^ 2) μ ∧ (∫ ω, ‖(F ω).val z‖ ^ 2 ∂μ) ≤ B) :
    Integrable (fun ω => diskNorm R (F ω)^2) μ ∧
      (∫ ω, diskNorm R (F ω)^2 ∂μ) ≤ (R+1) * B := by
  let u (θ : ℝ) (ω : Ω) := ‖(F ω).val (arc R θ)‖ ^ 2
  have hmeas : Measurable (Function.uncurry u) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · exact fun ω => (((F ω).val.continuous.comp (continuous_circleMap _ _)).norm.pow 2)
    · intro θ
      have hc : Continuous (fun f : Entire => ‖f.val (arc R θ)‖ ^ 2) :=
        ((continuous_eval_const (arc R θ)).comp continuous_subtype_val).norm.pow 2
      exact hc.measurable.comp hF
  have hn (θ : ℝ) (ω : Ω) : ‖u θ ω‖ = u θ ω := Real.norm_of_nonneg (sq_nonneg _)
  have hsup (θ : ℝ) : (∫ ω, u θ ω ∂μ) ≤ B := (hB _ (on_circle hR θ)).2
  have hpos (θ : ℝ) : 0 ≤ ∫ ω, u θ ω ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hu : Integrable (Function.uncurry u) (angleLaw.prod μ) := by
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact Eventually.of_forall fun θ => (hB _ (on_circle hR θ)).1
    · simp only [Function.uncurry_apply_pair, hn]
      refine (integrable_const B).mono'
        (hmeas.stronglyMeasurable.integral_prod_right.aestronglyMeasurable) ?_
      exact Eventually.of_forall fun θ =>
        le_trans (Real.norm_of_nonneg (hpos θ)).le (hsup θ)
  let A := (R+1) / (2 * π)
  have hA : 0 ≤ A := by unfold A; positivity
  have hdom (ω : Ω) : diskNorm R (F ω)^2 ≤ A * ∫ θ, u θ ω ∂angleLaw := by
    unfold A
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.two_pi_pos, mul_comm]
    exact circle_bound hR (F ω)
  have hmain : Integrable (fun ω => diskNorm R (F ω)^2) μ := by
    refine (hu.integral_prod_right.const_mul A).mono'
      (((continuous_diskNorm R).measurable.comp hF).pow_const 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω =>
      le_trans (Real.norm_of_nonneg (sq_nonneg _)).le (hdom ω)
  refine ⟨hmain, ?_⟩
  calc
    _ ≤ ∫ ω, A * (∫ θ, u θ ω ∂angleLaw) ∂μ :=
      integral_mono hmain (hu.integral_prod_right.const_mul A) hdom
    _ = A * ∫ θ, (∫ ω, u θ ω ∂μ) ∂angleLaw := by
      rw [integral_const_mul, integral_integral_swap hu]
    _ ≤ A * ∫ _ : ℝ, B ∂angleLaw :=
      mul_le_mul_of_nonneg_left (integral_mono hu.integral_prod_left (integrable_const B) hsup) hA
    _ = (R+1) * B := by
      unfold angleLaw A
      rw [setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left Real.two_pi_pos.le,
        smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ Real.two_pi_pos.ne']

/-- Equation (3) with any uniform pointwise second-moment bound on the outer disk. -/
theorem disk_second_moment {R B : ℝ} (hR : 0 ≤ R) {F : Ω → Entire} (hF : Measurable F)
    (hB : ∀ z ∈ closedBall (0 : ℂ) (R+1),
      Integrable (fun ω => ‖(F ω).val z‖ ^ 2) μ ∧ (∫ ω, ‖(F ω).val z‖ ^ 2 ∂μ) ≤ B) :
    Integrable (fun ω => diskNorm R (F ω)^2) μ ∧
      (∫ ω, diskNorm R (F ω)^2 ∂μ) ≤ (R+1)^2 * B := by
  have hk := random_disk_bound hR hF (μ := μ) (B := B)
    (fun z hz => hB z (sphere_subset_closedBall hz))
  have hb : 0 ≤ B :=
    (integral_nonneg (fun _ => sq_nonneg _)).trans (hB 0 (mem_closedBall_self (by linarith))).2
  exact ⟨hk.1,hk.2.trans (mul_le_mul_of_nonneg_right (by nlinarith) hb)⟩

end Window.Disk
