import Window.Cylinders
import Window.Targets

/-!
# Applying the analytic convergence criterion to the partition model

For the paper's actual functions X and an entire version G of the limiting
integral, this file reduces process convergence to real finite-dimensional
convergence and a second-moment bound on X. The latter is needed on each
integer-radius circle separately. No uniform moment bound is required of G.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction Window.Derivatives

namespace Window.Upgrade
open Window.Model Window.Derivatives Window.Cylinders Window.Disk Window.Targets

/-- The image law of the uniform distribution on all partitions of n. -/
def partitionLaw (n : ℕ) : ProbabilityMeasure Entire :=
  ⟨(Fintype.card (Nat.Partition n) : ℝ≥0∞)⁻¹ •
    ∑ q : Nat.Partition n, Measure.dirac (analyticX q), ⟨by
    rw [Measure.smul_apply,Measure.finset_sum_apply,smul_eq_mul]
    simp only [measure_univ, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast (Fintype.card_pos (α := Nat.Partition n)).ne')
      (ENNReal.natCast_ne_top _)⟩⟩

theorem integrable_partitionLaw (n : ℕ) (φ : Entire → ℝ) :
    Integrable φ (partitionLaw n).toMeasure := by
  have hp : (Fintype.card (Nat.Partition n) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Nat.Partition n)).ne'
  exact (integrable_finset_sum_measure.mpr (fun _ _ => integrable_dirac)).smul_measure
    (ENNReal.inv_ne_top.mpr hp)

theorem partitionLaw_integral (n : ℕ) (φ : Entire → ℝ) :
    (∫ f, φ f ∂(partitionLaw n).toMeasure) =
      (∑ q : Nat.Partition n, φ (analyticX q)) / Fintype.card (Nat.Partition n) := by
  unfold partitionLaw
  simp only [ProbabilityMeasure.toMeasure, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, integral_finset_sum_measure (fun _ _ => integrable_dirac),
    integral_dirac, div_eq_inv_mul]

/-- A single finite law on entire functions is tight, with no moment assumptions. -/
theorem tight_singleton (μ : Measure Entire) [IsFiniteMeasure μ] :
    IsTightMeasureSet {μ} := by
  classical
  apply IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro η hη
  obtain ⟨δ,hδ,hsum⟩ := ENNReal.exists_pos_sum_of_countable' hη.ne' ℕ
  let E := fun (n j : ℕ) => {f : Entire | (j:ℝ) ≤ diskNorm n f}
  have hchoose (n : ℕ) : ∃ j, μ (E n j) ≤ δ n := by
    have hm : Antitone (E n) := by
      intro a b hab f hf
      change (b:ℝ) ≤ diskNorm n f at hf
      exact le_trans (show (a:ℝ) ≤ b from Nat.cast_le.mpr hab) hf
    have he : ⋂ j, E n j = ∅ := by
      apply subset_antisymm _ (empty_subset _)
      intro f hf
      obtain ⟨j,hj⟩ := exists_nat_gt (diskNorm n f)
      exact not_le_of_gt hj (mem_iInter.mp hf j)
    have ht := tendsto_measure_iInter_atTop (μ := μ) (s := E n)
      (fun j => (isClosed_le continuous_const (continuous_diskNorm n)).measurableSet.nullMeasurableSet)
      hm ⟨0,measure_ne_top _ _⟩
    rw [he,measure_empty] at ht
    exact (ENNReal.tendsto_nhds_zero.mp ht _ (hδ n)).exists
  choose b hb using hchoose
  refine ⟨closure (Montel.family (fun n => (b n : ℝ))),
    Montel.compact_closure_family _, ?_⟩
  intro ν hν
  obtain rfl := Set.mem_singleton_iff.mp hν
  refine le_trans (measure_mono ?_)
    ((measure_iUnion_le (fun n => E n (b n))).trans ((ENNReal.tsum_le_tsum hb).trans hsum.le))
  intro f hf
  apply Classical.byContradiction
  intro hnot
  apply hf
  apply subset_closure
  intro n z hz
  have hlt : diskNorm n f < (b n : ℝ) :=
    lt_of_not_ge (fun h => hnot (mem_iUnion.mpr ⟨n,h⟩))
  haveI : CompactSpace (↥(Metric.closedBall (0:ℂ) (n:ℝ))) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact (ContinuousMap.norm_coe_le_norm
    (f.val.restrict (Metric.closedBall (0 : ℂ) n)) ⟨z,hz⟩).trans hlt.le

/-- A local second-moment hypothesis for the actual uniform partition model. -/
def PartitionSecondMoments : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, ∀ n : ℕ, ∀ z ∈ Metric.sphere (0 : ℂ) ((m:ℝ)+1),
    (∑ q : Nat.Partition n, ‖X q z‖^2) / Fintype.card (Nat.Partition n) ≤ C

theorem partition_tight (h : PartitionSecondMoments) :
    IsTightMeasureSet (range (fun i => (partitionLaw i).toMeasure)) := by
  apply Montel.tight_of_second_moments
  · rintro _ ⟨n,rfl⟩
    infer_instance
  · intro m
    obtain ⟨C,hC⟩ := h m
    refine ⟨C,?_⟩
    rintro _ ⟨n,rfl⟩ z hz
    refine ⟨integrable_partitionLaw _ _, ?_⟩
    rw [partitionLaw_integral]
    exact hC n z hz

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Ω → C(ℝ,ℝ)} {G : Ω → Entire}

/-- The joint laws of the first d evaluations, using only real-valued variables. -/
def RealSamples (μ : Measure Ω) (G : Ω → Entire) : Prop :=
  ∀ d : ℕ, Weak (fun _ q (i : Fin d) => realTrace (analyticX q) (site i.val)) μ
    (fun ω (i : Fin d) => realTrace (G ω) (site i.val))

private def imageLaw (hG : Measurable G) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ProbabilityMeasure Entire := ⟨μ.map G,isProbabilityMeasure_map hG.aemeasurable⟩

private theorem mapped (hG : Measurable G) (φ : Entire →ᵇ ℝ) :
    (∫ f, φ f ∂(imageLaw hG μ).toMeasure) = ∫ ω, φ (G ω) ∂μ :=
  integral_map hG.aemeasurable φ.continuous.measurable.aestronglyMeasurable

private theorem full_samples (hG : IntegralVersion μ W G) (hr : RealSamples μ G) :
    sampleConvergence partitionLaw (imageLaw hG.2.1 μ) atTop := by
  intro d ψ
  let lift : C(Fin d → ℝ, Fin d → ℂ) :=
    ⟨fun v i => (v i : ℂ),continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)⟩
  have hc (z : ℂ) (hz : z.im = 0) : (z.re : ℂ) = z := by
    simpa only [hz, Complex.ofReal_zero,zero_mul,add_zero] using Complex.re_add_im z
  have hsample (f : Entire) (hf : ∀ x : ℝ, (f.val x).im = 0) :
      lift (fun i => realTrace f (site i.val)) = samples d f := by
    funext i
    exact hc _ (hf _)
  have heq (n : ℕ) :
      (∫ f, ψ (samples d f) ∂(partitionLaw n).toMeasure) =
        (∑ q : Nat.Partition n, ψ (lift fun i => realTrace (analyticX q) (site i.val))) /
          Fintype.card (Nat.Partition n) := by
    rw [partitionLaw_integral]
    congr 1
    exact Finset.sum_congr rfl fun q _ => congrArg ψ
      (hsample (analyticX q) (real_on_axis q)).symm
  have heq' : (∫ f, ψ (samples d f) ∂(imageLaw hG.2.1 μ).toMeasure) =
      ∫ ω, ψ (lift fun i => realTrace (G ω) (site i.val)) ∂μ := by
    refine (mapped hG.2.1 (ψ.compContinuous (samples d))).trans ?_
    apply integral_congr_ae
    filter_upwards [hG.2.2.1] with ω hω
    exact congrArg ψ (hsample (G ω) hω).symm
  simp_rw [heq, heq']
  exact hr d (ψ.compContinuous lift)

/-- Theorem 1 for the given model under the two explicit analytic inputs. -/
theorem partition_weak (hG : IntegralVersion μ W G) (hr : RealSamples μ G)
    (hm : PartitionSecondMoments) :
    Weak (fun _ q => analyticX q) μ G := by
  have ht : IsTightMeasureSet (laws partitionLaw (imageLaw hG.2.1 μ)) :=
    (tight_singleton (imageLaw hG.2.1 μ).toMeasure).union (partition_tight hm)
  have h := weak_of_tight_of_samples ht (full_samples hG hr)
  intro φ
  have hφ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h φ
  simp_rw [partitionLaw_integral, mapped] at hφ
  exact hφ

theorem entire_of_realSamples (hG : IntegralVersion μ W G) (hr : RealSamples μ G)
    (hm : PartitionSecondMoments) : EntireLimit :=
  ⟨Ω, inferInstance, μ, inferInstance, W, G, hG, partition_weak hG hr hm⟩

theorem smooth_of_realSamples (hG : IntegralVersion μ W G) (hr : RealSamples μ G)
    (hm : PartitionSecondMoments) : SmoothLimit :=
  smooth_of_entire (entire_of_realSamples hG hr hm)

end Window.Upgrade
