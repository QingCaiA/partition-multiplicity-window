import Mathlib.Probability.Variance
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Basic

noncomputable section
open MeasureTheory ProbabilityTheory
namespace Window.Moment
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem norm_sq (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

private theorem real_variance {Z : ℕ → Ω → ℝ} (hi : iIndepFun Z μ)
    (hy : ∀ j, MemLp (Z j) 2 μ) (s : Finset ℕ) :
    (∫ ω, ((∑ j ∈ s, Z j ω) - ∫ η, ∑ j ∈ s, Z j η ∂μ)^2 ∂μ) ≤
      ∑ j ∈ s, ∫ ω, Z j ω ^ 2 ∂μ := by
  have hm : MemLp (∑ j ∈ s, Z j) 2 μ := memLp_finset_sum' s fun j _ => hy j
  simp_rw [← Finset.sum_apply]
  rw [← variance_eq_integral hm.aestronglyMeasurable.aemeasurable,
    IndepFun.variance_sum (fun j _ => hy j) (fun _ _ _ _ h => hi.indepFun h)]
  exact Finset.sum_le_sum fun j _ => variance_le_expectation_sq (hy j).aestronglyMeasurable

/-- The variance of a finite sum of independent complex random variables is
bounded by the sum of their individual uncentered second moments. -/
theorem variance_bound {Y : ℕ → Ω → ℂ} (hi : iIndepFun Y μ)
    (hy : ∀ j, MemLp (Y j) 2 μ) (s : Finset ℕ) :
    (∫ ω, ‖(∑ j ∈ s, Y j ω) - ∫ η, ∑ j ∈ s, Y j η ∂μ‖^2 ∂μ) ≤
      ∑ j ∈ s, ∫ ω, ‖Y j ω‖^2 ∂μ := by
  let Z := fun ω => ∑ j ∈ s, Y j ω
  have hz : MemLp Z 2 μ := memLp_finset_sum s fun j _ => hy j
  have hint := hz.integrable one_le_two
  have hre : (∫ ω, (Z ω).re ∂μ) = (∫ ω, Z ω ∂μ).re := integral_re hint
  have him : (∫ ω, (Z ω).im ∂μ) = (∫ ω, Z ω ∂μ).im := integral_im hint
  let c := ∫ ω, Z ω ∂μ
  have hc : MemLp (fun ω => Z ω - c) 2 μ := hz.sub (memLp_const c)
  have hr : Integrable (fun ω => (Z ω - c).re^2) μ := hc.re.integrable_sq
  have hq : Integrable (fun ω => (Z ω - c).im^2) μ := hc.im.integrable_sq
  have hsplit (j : ℕ) : (∫ ω, ‖Y j ω‖^2 ∂μ) =
      (∫ ω, (Y j ω).re^2 ∂μ) + ∫ ω, (Y j ω).im^2 ∂μ := by
    simp_rw [norm_sq]
    exact integral_add (hy j).re.integrable_sq (hy j).im.integrable_sq
  change (∫ ω, ‖Z ω - c‖^2 ∂μ) ≤ _
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp_rw [norm_sq]
  rw [integral_add hr hq]
  unfold c
  simp_rw [Complex.sub_re, Complex.sub_im, ← hre, ← him]
  unfold Z
  simp_rw [Complex.re_sum, Complex.im_sum]
  refine add_le_add ?_ ?_
  · exact real_variance (Z := fun j ω => (Y j ω).re)
      (hi.comp (fun _ => Complex.re) (fun _ => Complex.measurable_re))
      (fun j => (hy j).re) s
  · exact real_variance (Z := fun j ω => (Y j ω).im)
      (hi.comp (fun _ => Complex.im) (fun _ => Complex.measurable_im))
      (fun j => (hy j).im) s

end Window.Moment
