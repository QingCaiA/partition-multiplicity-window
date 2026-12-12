import Window.Targets
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.MeasureTheory.Function.L2Space

/-! Gaussian projection laws determine second moments of the driving process.
The variance parameter is recovered by differentiating the MGF at zero. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace Window.Gaussian
open Window.Targets
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem normal_second {F : Ω → ℝ} {v : ℝ} (h : centeredNormal μ F v) :
    MemLp F 2 μ ∧ (∫ ω, F ω ^ 2 ∂μ) = v := by
  obtain ⟨hm,w,rfl,hg⟩ := h
  have he (t : ℝ) : mgf F μ t = Real.exp ((w : ℝ) * t^2 / 2) := by
    rw [mgf_gaussianReal hg]
    simp
  have hi : (0:ℝ) ∈ interior (integrableExpSet F μ) := by
    have hall : integrableExpSet F μ = univ := by
      refine eq_univ_of_forall fun x => mgf_pos_iff.mp ?_
      rw [he x]
      exact Real.exp_pos _
    simp [hall]
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    (integrable_pow_of_mem_interior_integrableExpSet hi 2), ?_⟩
  change (∫ ω, (F ^ 2) ω ∂μ) = _
  rw [← iteratedDeriv_mgf_zero hi 2]
  have hd (t : ℝ) : HasDerivAt (mgf F μ) ((w:ℝ)*t*mgf F μ t) t := by
    rw [funext he]
    convert ((((hasDerivAt_id' t).pow 2).const_mul (w:ℝ)).div_const 2).exp using 1
    ring
  have hd' : deriv (mgf F μ) = fun x => (w:ℝ) * x * mgf F μ x :=
    funext fun x => (hd x).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd',
    (((hasDerivAt_id' (0:ℝ)).const_mul (w:ℝ)).mul (hd 0)).deriv, he]
  simp

variable {W : Ω → C(ℝ, ℝ)}

theorem brownian_second (hw : Brownian μ W) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    MemLp (fun ω => W ω s) 2 μ ∧ (∫ ω, (W ω s)^2 ∂μ) = s := by
  apply normal_second
  simpa using hw.2.2 1 (fun _ => s) (fun _ => 1) (fun _ => hs)

theorem brownian_product (hw : Brownian μ W) (s t : ℝ)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    Integrable (fun ω => W ω s * W ω t) μ :=
  (brownian_second hw s hs).1.integrable_mul (brownian_second hw t ht).1

theorem brownian_cov (hw : Brownian μ W) (s t : ℝ)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ ω, W ω s * W ω t ∂μ) = min s t := by
  let u : Fin 2 → ℝ := fun i => if i = 0 then s else t
  have hu : ∀ i, u i ∈ Icc (0:ℝ) 1 := by
    intro i
    unfold u
    split <;> assumption
  have hp := (normal_second (hw.2.2 2 u (fun _ => 1) hu)).2
  simp only [Fin.sum_univ_two, u, if_true, one_ne_zero, if_false, one_mul, min_self,
    min_comm t s] at hp
  obtain ⟨hs2,hsq⟩ := brownian_second hw s hs
  obtain ⟨ht2,htq⟩ := brownian_second hw t ht
  have hm := brownian_product hw s t hs ht
  have he : (fun ω => (W ω s + W ω t)^2) =
      fun ω => (W ω s)^2 + 2 * (W ω s * W ω t) + (W ω t)^2 := by
    funext ω
    ring
  have haf : Integrable (fun ω => (W ω s)^2 + 2 * (W ω s * W ω t)) μ :=
    hs2.integrable_sq.add (hm.const_mul 2)
  rw [he, integral_add haf ht2.integrable_sq,
    integral_add hs2.integrable_sq (hm.const_mul 2), integral_const_mul, hsq, htq] at hp
  linarith

end Window.Gaussian
