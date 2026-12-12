import Window.JointData

/-!
# Independent realizations of the three marginal laws

Pulling the defining properties back along probability-preserving
projections lets the three limits share a single product sample space.
-/

noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Window.Derivatives
namespace Window.Joint
open Window.Derivatives Window.Targets
variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
variable {α : Measure A} {β : Measure B} {γ : Measure C}
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
local instance : MeasurableSpace C(ℝ,ℝ) := borel C(ℝ,ℝ)
local instance : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩
scoped instance (p : ℝ≥0∞) [Fact (1 ≤ p)] : MeasurableSpace (Vague.Seq p) := borel (Vague.Seq p)
scoped instance (p : ℝ≥0∞) [Fact (1 ≤ p)] : BorelSpace (Vague.Seq p) := ⟨rfl⟩

theorem proj₁ [IsProbabilityMeasure β] : MeasurePreserving Prod.fst (α.prod β) α :=
  ⟨measurable_fst, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩

theorem proj₂ [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    MeasurePreserving Prod.snd (α.prod β) β :=
  ⟨measurable_snd, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩

private theorem lift_normal {r : B → A} (h : MeasurePreserving r β α)
    {X : A → ℝ} {v : ℝ} (hx : centeredNormal α X v) :
    centeredNormal β (X ∘ r) v := by
  obtain ⟨hm,w,hv,he⟩ := hx
  exact ⟨hm.comp h.measurable, w, hv, by rw [← Measure.map_map hm h.measurable, h.map_eq, he]⟩

theorem lift_occupancy {r : B → A} (h : MeasurePreserving r β α)
    {f : Fin k → Vague.Test} {U : A → Fin k → ℝ} (hu : OccupancyLaw α f U) :
    OccupancyLaw β f (U ∘ r) :=
  ⟨hu.1.comp h.measurable, fun c => lift_normal h (hu.2 c)⟩

theorem lift_ranked {r : B → A} (h : MeasurePreserving r β α)
    {R : A → Vague.Seq p} (hr : RankedLaw α R) :
    RankedLaw β (R ∘ r) := by
  obtain ⟨hm,E,hE,hi,ht,hw⟩ := hr
  refine ⟨hm.comp h.measurable, fun i => E i ∘ r, fun i => (hE i).comp h.measurable,
    ?_, ?_, h.quasiMeasurePreserving.ae hw⟩
  · apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro s sets hs
    have hm' : MeasurableSet (⋂ i ∈ s, E i ⁻¹' sets i) :=
      MeasurableSet.biInter s.countable_toSet fun i h' => (hE i) (hs i h')
    have he := h.measure_preimage hm'.nullMeasurableSet
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi s hs] at he
    simp only [Function.comp_def, Set.preimage_iInter] at he
    refine he.trans (Finset.prod_congr rfl fun i hi' => ?_)
    exact (h.measure_preimage ((hE i) (hs i hi')).nullMeasurableSet).symm
  · intro x hx i
    have he := h.measure_preimage (measurableSet_lt
      (measurable_const (a := x)) (hE i)).nullMeasurableSet
    exact (congrArg ENNReal.toReal he).trans (ht x hx i)

theorem lift_integral {r : B → A} (h : MeasurePreserving r β α)
    {W : A → C(ℝ,ℝ)} {G : A → Entire} (hg : IntegralVersion α W G) :
    IntegralVersion β (W ∘ r) (G ∘ r) := by
  obtain ⟨⟨hw,hz,hc⟩,hm,hreal,ht⟩ := hg
  refine ⟨⟨hw.comp h.measurable, h.quasiMeasurePreserving.ae hz,
    fun k u c hu => lift_normal h (hc k u c hu)⟩,
    hm.comp h.measurable, h.quasiMeasurePreserving.ae hreal, ?_⟩
  intro z
  obtain ⟨hi,hi',hl⟩ := ht z
  refine ⟨(h.integrable_comp hi.aestronglyMeasurable).mpr hi, fun N hN =>
    (h.integrable_comp (hi' N hN).aestronglyMeasurable).mpr (hi' N hN), ?_⟩
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hmap := integral_map h.aemeasurable
    (f := fun a => ‖brownSum n (W a) z - (G a).val z‖^2)
    (by rw [h.map_eq]; exact (hi' n hn).aestronglyMeasurable)
  rw [h.map_eq] at hmap
  exact hmap

section
variable [IsProbabilityMeasure α] [IsProbabilityMeasure β] [IsProbabilityMeasure γ]
variable {U V D : Type} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace D]

theorem independent (G : A → U) (R : B → V) (Z : C → D)
    (hg : Measurable G) (hr : Measurable R) (hz : Measurable Z) :
    IndependentTriple (α.prod (β.prod γ))
      (fun a => G a.1) (fun a => R a.2.1) (fun a => Z a.2.2) := by
  intro a b c ha hb hc
  have he : ((fun x : A × B × C => G x.1) ⁻¹' a ∩
      (fun x : A × B × C => R x.2.1) ⁻¹' b ∩
      (fun x : A × B × C => Z x.2.2) ⁻¹' c) =
      (G ⁻¹' a) ×ˢ (R ⁻¹' b) ×ˢ (Z ⁻¹' c) := by
    ext x
    simp [and_assoc]
  have h1 : MeasurePreserving Prod.fst (α.prod (β.prod γ)) α := proj₁
  have h2 : MeasurePreserving (fun x => x.2.1) (α.prod (β.prod γ)) β := proj₁.comp proj₂
  have h3 : MeasurePreserving (fun x => x.2.2) (α.prod (β.prod γ)) γ := proj₂.comp proj₂
  rw [he, Measure.prod_prod, Measure.prod_prod]
  exact (mul_assoc _ _ _).symm.trans (congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (h1.measure_preimage (hg ha).nullMeasurableSet).symm
      (h2.measure_preimage (hr hb).nullMeasurableSet).symm)
    (h3.measure_preimage (hz hc).nullMeasurableSet).symm)

end
end Window.Joint
