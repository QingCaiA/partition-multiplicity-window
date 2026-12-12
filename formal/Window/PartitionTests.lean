import Window.Characteristic
import Window.Upgrade

/-!
# From characteristic functions on partitions to finite-dimensional weak limits

The compact second-moment argument supplies tightness before projecting.
The frequency assumption is stated directly as a uniform average over the
actual finite type of partitions.
-/

open Filter Set MeasureTheory
open scoped Topology ENNReal Window.Derivatives BoundedContinuousFunction
noncomputable section
namespace Window.PartitionTests
open Window.Model Window.Derivatives Window.Cylinders Window.Characteristic
variable {d : ℕ}

/-- Arbitrary finite sampling on the real axis. -/
def evaluation (x : Fin d → ℝ) : C(Entire, Vec d) :=
  ⟨fun f i => realTrace f (x i), continuous_pi fun i =>
    Complex.continuous_re.comp
      ((continuous_eval_const (x i : ℂ)).comp continuous_subtype_val)⟩

private theorem complex_average (n : ℕ) (f : Entire → ℂ) :
    (∫ z, f z ∂(Upgrade.partitionLaw n).toMeasure) =
      (∑ q : Nat.Partition n, f (analyticX q)) / (Fintype.card (Nat.Partition n) : ℂ) := by
  unfold Upgrade.partitionLaw
  simp only [ProbabilityMeasure.toMeasure, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Complex.real_smul,
    integral_finset_sum_measure (fun _ _ => integrable_dirac), integral_dirac,
    Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul]

private def projectionLaw (x : Fin d → ℝ) (P : ProbabilityMeasure Entire) : Law d :=
  ⟨P.toMeasure.map (evaluation x),
    isProbabilityMeasure_map (evaluation x).continuous.measurable.aemeasurable⟩

private theorem projected {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
    (x : Fin d → ℝ) (P : ProbabilityMeasure Entire) {f : Vec d → B} (hf : Continuous f) :
    (∫ y, f y ∂(projectionLaw x P).toMeasure) =
    ∫ z, f (evaluation x z) ∂P.toMeasure :=
  integral_map (evaluation x).continuous.measurable.aemeasurable hf.aestronglyMeasurable

private theorem tight_projection (hm : Upgrade.PartitionSecondMoments)
    (x : Fin d → ℝ) (P : ProbabilityMeasure Entire) :
    IsTightMeasureSet (Characteristic.laws
      (fun n => projectionLaw x (Upgrade.partitionLaw n)) (projectionLaw x P)) := by
  have ht : IsTightMeasureSet (Cylinders.laws Upgrade.partitionLaw P) :=
    (Upgrade.tight_singleton P.toMeasure).union (Upgrade.partition_tight hm)
  refine (ht.map (evaluation x).continuous).subset ?_
  rintro _ (rfl | ⟨n,rfl⟩)
  · exact ⟨P.toMeasure, Or.inl rfl, rfl⟩
  · exact ⟨(Upgrade.partitionLaw n).toMeasure, Or.inr ⟨n,rfl⟩, rfl⟩

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Ω → C(ℝ,ℝ)} {G : Ω → Entire}

/-- The finite evaluation convergence holds at any prescribed real points. -/
theorem weak_at_points (hG : Measurable G) (hm : Upgrade.PartitionSecondMoments)
    (x : Fin d → ℝ)
    (hc : ∀ c : Fin d → ℝ, Tendsto (fun n =>
      (∑ q : Nat.Partition n, Fourier.wave (∑ i, c i * (Model.X q (x i:ℂ)).re)) /
        (Fintype.card (Nat.Partition n) : ℂ)) atTop
        (𝓝 (∫ ω, Fourier.wave (∑ i, c i * realTrace (G ω) (x i)) ∂μ))) :
    Targets.Weak (fun _ q i => realTrace (analyticX q) (x i)) μ
      (fun ω i => realTrace (G ω) (x i)) := by
  let P : ProbabilityMeasure Entire := ⟨μ.map G,isProbabilityMeasure_map hG.aemeasurable⟩
  have hh : CharConvergence
      (fun n => projectionLaw x (Upgrade.partitionLaw n)) (projectionLaw x P) := by
    intro c
    rw [projected x P (chi_continuous c), show P.toMeasure = μ.map G from rfl,
      integral_map (f := fun z => chi c (evaluation x z)) hG.aemeasurable ((chi_continuous c).comp
        (evaluation x).continuous).aestronglyMeasurable]
    refine (hc c).congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [projected x (Upgrade.partitionLaw n) (chi_continuous c), complex_average]
    rfl
  have hw := weak_of_tight (tight_projection hm x P) hh
  intro ψ
  have hp := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw ψ
  rw [projected x P ψ.continuous, show P.toMeasure = μ.map G from rfl,
    integral_map (f := fun z => ψ (evaluation x z)) hG.aemeasurable (ψ.continuous.comp
      (evaluation x).continuous).aestronglyMeasurable] at hp
  refine hp.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [projected x (Upgrade.partitionLaw n) ψ.continuous]
  exact Upgrade.partitionLaw_integral n (ψ.compContinuous (evaluation x))

/-- The precise RealSamples input for the entire-function upgrade. -/
theorem partition_tests (hG : Targets.IntegralVersion μ W G)
    (hm : Upgrade.PartitionSecondMoments)
    (hc : ∀ {d : ℕ} (x c : Fin d → ℝ), Tendsto (fun n =>
      (∑ q : Nat.Partition n, Fourier.wave (∑ i, c i * (Model.X q (x i:ℂ)).re)) /
        (Fintype.card (Nat.Partition n) : ℂ)) atTop
        (𝓝 (∫ ω, Fourier.wave (∑ i, c i * realTrace (G ω) (x i)) ∂μ))) :
    Upgrade.RealSamples μ G :=
  fun d => weak_at_points hG.2.1 hm (fun i : Fin d => site i.val) (hc _)

end Window.PartitionTests
