import Window.JointCriterion

/-!
# Concentration on neighborhoods in products

A limit law on each factor is tight. The closed-set inequality for weak
convergence transfers the bound on a compact set's open neighborhoods.
The tube lemma then combines the bounds across the product.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal Window.Derivatives
namespace Window.Joint
open Window.Derivatives Window.JointCriterion

/-- Countable sums of one-coordinate vectors approximate every finite-p sequence. -/
theorem seq_second {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    SecondCountableTopology (Vague.Seq p) := by
  let trunc := fun (s : Finset ℕ) (v : ℕ → ℝ) =>
    ∑ i ∈ s, lp.single (E := fun _ : ℕ => ℝ) p i (v i)
  have hc (s : Finset ℕ) : Continuous (trunc s) :=
    continuous_finset_sum _ fun i _ =>
      (lp.isometry_single (E := fun _ : ℕ => ℝ) (p := p) i).continuous.comp (continuous_apply i)
  have hd : Dense (⋃ s, range (trunc s)) := by
    intro x
    apply mem_closure_of_tendsto (lp.hasSum_single hp x)
    exact Eventually.of_forall fun s => mem_iUnion.mpr ⟨s, x, rfl⟩
  haveI : TopologicalSpace.SeparableSpace (Vague.Seq p) :=
    hd.isSeparable_iff.mp (TopologicalSpace.IsSeparable.iUnion
      (fun s => TopologicalSpace.isSeparable_range (hc s)))
  exact UniformSpace.secondCountable_of_separable _

scoped instance entire_second : SecondCountableTopology Entire := by
  exact (Topology.IsEmbedding.subtypeVal (p := fun f : C(ℂ,ℂ) =>
    Differentiable ℂ f)).secondCountableTopology

scoped instance entire_pseudo : TopologicalSpace.PseudoMetrizableSpace Entire := by
  change TopologicalSpace.PseudoMetrizableSpace {f : C(ℂ,ℂ) // Differentiable ℂ f}
  infer_instance

section
variable {A B : Type} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
  [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]

def push (f : A → B) (hf : Measurable f) (μ : ProbabilityMeasure A) : ProbabilityMeasure B :=
  μ.map hf.aemeasurable

theorem concentrates_of_weak [HasOuterApproxClosed A]
    {ν : ℕ → ProbabilityMeasure A} {μ : ProbabilityMeasure A}
    (ht : IsTightMeasureSet {μ.toMeasure}) (hw : Tendsto ν atTop (𝓝 μ)) :
    Concentrates ν μ := by
  intro ε hε
  obtain ⟨K,hK,hk⟩ := IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    ht (ENNReal.ofReal (ε/2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
  refine ⟨K,hK, fun U hu hsub => ?_⟩
  have hb : μ.toMeasure Uᶜ < ENNReal.ofReal ε := by
    refine ((measure_mono (compl_subset_compl.mpr hsub)).trans
      (hk _ (mem_singleton _))).trans_lt ?_
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε)
  have hl := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw hu.isClosed_compl
  exact ⟨hb.le, (eventually_lt_of_limsup_lt (hl.trans_lt hb)).mono fun _ h => h.le⟩

private theorem tube_bound {U : Set (A × B)} {a : Set A} {b : Set B}
    (ha : IsOpen a) (hb : IsOpen b) (hu : a ×ˢ b ⊆ U)
    (ν : ProbabilityMeasure (A × B)) {ε : ℝ} (hε : 0 < ε)
    (h1 : (push Prod.fst measurable_fst ν).toMeasure aᶜ ≤ ENNReal.ofReal (ε/2))
    (h2 : (push Prod.snd measurable_snd ν).toMeasure bᶜ ≤ ENNReal.ofReal (ε/2)) :
    ν.toMeasure Uᶜ ≤ ENNReal.ofReal ε := by
  rw [push, ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_fst
    ha.measurableSet.compl] at h1
  rw [push, ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_snd
    hb.measurableSet.compl] at h2
  have hs : Uᶜ ⊆ Prod.fst ⁻¹' aᶜ ∪ Prod.snd ⁻¹' bᶜ := by
    intro x hx
    by_cases h : x.1 ∈ a
    · exact Or.inr (fun hh => hx (hu ⟨h,hh⟩))
    exact Or.inl h
  refine (measure_mono hs).trans ((measure_union_le _ _).trans
    ((add_le_add h1 h2).trans_eq ?_))
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

theorem concentrates_prod [SecondCountableTopology A] [SecondCountableTopology B]
    {ν : ℕ → ProbabilityMeasure (A × B)} {μ : ProbabilityMeasure (A × B)}
    (h1 : Concentrates (fun n => push Prod.fst measurable_fst (ν n))
      (push Prod.fst measurable_fst μ))
    (h2 : Concentrates (fun n => push Prod.snd measurable_snd (ν n))
      (push Prod.snd measurable_snd μ)) : Concentrates ν μ := by
  intro ε hε
  obtain ⟨K,hK,hk⟩ := h1 (ε/2) (half_pos hε)
  obtain ⟨L,hL,hl⟩ := h2 (ε/2) (half_pos hε)
  refine ⟨K ×ˢ L, hK.prod hL, fun U hu hs => ?_⟩
  obtain ⟨a,b,ha,hb,hka,hlb,hab⟩ := generalized_tube_lemma hK hL hu hs
  obtain ⟨hm1,hv1⟩ := hk a ha hka
  obtain ⟨hm2,hv2⟩ := hl b hb hlb
  refine ⟨tube_bound ha hb hab μ hε hm1 hm2, ?_⟩
  filter_upwards [hv1,hv2] with n hn1 hn2
  exact tube_bound ha hb hab (ν n) hε hn1 hn2

end
end Window.Joint
