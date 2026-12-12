import Window.TheoremOne
import Window.Factorization
import Window.JointWeak
import Window.JointOccupancy

/-!
# The uniform partition theorems

This file imports the complete chain. No local limit, tightness, existence,
coupling, moment, or independence assertion is a hypothesis of the final
theorems. The finite joint target uses the *same* uniform partition for
all observables. The product in the limit is constructed only after the
characteristic functions of that common finite sample have been compared.
-/

noncomputable section
open scoped ENNReal Topology
namespace Window

theorem occupancy_limit : Estimates.OccupancyLimit :=
  Joint.occupancy_of_scalar Full.occupancy_characteristic

/-- Theorem 2 with all analytic, sequence-valued and occupancy components. -/
theorem joint_limit : Targets.JointLimit :=
  Joint.full_joint entire_limit
    (fun p _ hp hf => (Fourier.ranked_and_vague p hp hf).1)
    occupancy_limit (fun p _ _ _ _ f => Full.factorization p f)

/-- This spelling also lists the two marginal consequences explicitly. -/
theorem theorem_two :
    Targets.JointLimit ∧ Estimates.OccupancyLimit ∧
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → ∀ hf : p ≠ ⊤,
      Targets.RankedLimit p ∧ Targets.PointLimit p hf :=
  ⟨joint_limit, occupancy_limit, Fourier.ranked_and_vague⟩

/-- Both main statements, together with the two quantitative approximation
statements (2) and (4), against the original target definitions. -/
theorem manuscript :
    Targets.EntireLimit ∧ Targets.SmoothLimit ∧ Targets.DerivativeCovariance ∧
    Targets.JointLimit ∧ Estimates.OccupancyLimit ∧
    Assembly.LatticeEstimate ∧ Estimates.DiskApproximation :=
  ⟨entire_limit, smooth_limit, derivative_covariance, joint_limit, occupancy_limit,
    Fourier.local_limit, disk_approximation⟩

/-- For any finite test list the original joint model also gives weak
convergence after simultaneously retaining the analytic field, all real
derivatives on a compact interval, ranks, the point measure and tests. -/
theorem joint_observables (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hf : p ≠ ⊤)
    {k : ℕ} (f : Fin k → Vague.Test) (a b : ℝ) :
    ∃ (S : Type) (_ : MeasurableSpace S) (μ : MeasureTheory.Measure S),
    MeasureTheory.IsProbabilityMeasure μ ∧
    ∃ (W : S → C(ℝ,ℝ)) (G : S → Derivatives.Entire) (R : S → Vague.Seq p) (Z : S → Fin k → ℝ),
      Targets.IntegralVersion μ W G ∧ Targets.RankedLaw μ R ∧ Targets.OccupancyLaw μ f Z ∧
      Targets.Weak (fun _ q =>
        (Model.analyticX q, Derivatives.traceMap (Set.Icc a b) (Model.analyticX q),
          Model.Y p q, Vague.points hf (Model.Y p q),
          fun i => Model.U (Vague.extendZero (f i)) q)) μ
        (fun ω => (G ω, Derivatives.traceMap (Set.Icc a b) (G ω), R ω,
          Vague.points hf (R ω), Z ω)) := by
  obtain ⟨S,m,μ,hμ,W,G,R,Z,hG,hR,hZ,_,hw⟩ := joint_limit p hp hf k f
  refine ⟨S,m,μ,hμ,W,G,R,Z,hG,hR,hZ,?_⟩
  let F := fun w : Derivatives.Entire × Vague.Seq p × (Fin k → ℝ) =>
    (w.1, Derivatives.traceMap (Set.Icc a b) w.1, w.2.1, Vague.points hf w.2.1, w.2.2)
  have hc : Continuous F :=
    continuous_fst.prodMk (((Derivatives.continuous_traceMap _).comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_snd).prodMk
       (((Vague.continuous_points hf).comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd))))
  exact hw.map F hc

end Window
