import Window.JointEmpirical

/-!
# Joint weak convergence and independence

The only joint input is factorization of finite Fourier tests. Tightness is
derived from the three marginal limits, and the limiting random elements
are realized on a common product probability space.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Window.Derivatives BoundedContinuousFunction
namespace Window.Joint
open Window.Model Window.Derivatives Window.Targets Window.JointCriterion
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

section Projection
variable {A B C : Type} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
  [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
  [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]

omit [TopologicalSpace A] [BorelSpace A] [TopologicalSpace B] [BorelSpace B]
  [TopologicalSpace C] [BorelSpace C] in
private theorem push_comp (f : A → B) (hf : Measurable f)
    (g : B → C) (hg : Measurable g) (μ : ProbabilityMeasure A) :
    push g hg (push f hf μ) = push (g ∘ f) (hg.comp hf) μ := by
  apply Subtype.ext
  exact Measure.map_map hg hf

private theorem push_converges [T1Space A] {S : Type} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Nat.Partition n → A) {Y : S → A} (hy : Measurable Y)
    (g : A → B) (hg : Measurable g)
    (hw : Weak (fun n q => g (X n q)) μ (g ∘ Y)) :
    Tendsto (fun n => push g hg (empirical n (X n))) atTop
      (𝓝 (push g hg (imageLaw μ hy))) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_
  intro φ
  have he (ν : ProbabilityMeasure A) :
      (∫ x, φ x ∂(push g hg ν).toMeasure) = ∫ x, φ (g x) ∂ν.toMeasure :=
    integral_map hg.aemeasurable φ.continuous.measurable.aestronglyMeasurable
  have h' : (∫ x, φ (g x) ∂(imageLaw μ hy).toMeasure) = ∫ x, φ (g (Y x)) ∂μ :=
    integral_map hy.aemeasurable (φ.continuous.measurable.comp hg).aestronglyMeasurable
  simp_rw [he, empirical_real, h']
  exact hw φ

end Projection

section CommonLaw
variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  {α : Measure A} {β : Measure B} {γ : Measure C}
  [IsProbabilityMeasure α] [IsProbabilityMeasure β] [IsProbabilityMeasure γ]
  {G : A → Entire} {R : B → Vague.Seq p} {Z : C → Fin k → ℝ}

omit [IsProbabilityMeasure α] [IsProbabilityMeasure β] in
private theorem weak_pull {D : Type} [MeasurableSpace D] [TopologicalSpace D] [BorelSpace D]
    {Y : B → D} (hm : Measurable Y) {X : (n : ℕ) → Nat.Partition n → D}
    (hw : Weak X β Y) {r : A → B} (hr : MeasurePreserving r α β) :
    Weak X α (Y ∘ r) := by
  intro φ
  have hg : Measurable (fun x => φ (Y x)) := φ.continuous.measurable.comp hm
  have h := integral_map hr.aemeasurable hg.aestronglyMeasurable
  rw [hr.map_eq] at h
  rw [← show (∫ x, φ (Y x) ∂β) = (∫ x, φ ((Y ∘ r) x) ∂α) from h]
  exact hw φ

set_option maxHeartbeats 1600000 in
theorem marginal_concentration (hp : p ≠ ⊤)
    (hg : Measurable G) (hr : Measurable R) (hz : Measurable Z)
    (hwG : Weak (fun _ q => analyticX q) α G)
    (hwR : Weak (fun _ q => Y p q) β R)
    {f : Fin k → Vague.Test} (hwZ : Weak (occ f) γ Z) :
    Concentrates (population p f) (jointLaw α β γ hg hr hz) := by
  haveI := seq_second hp
  have h₁ : MeasurePreserving Prod.fst (α.prod (β.prod γ)) α := proj₁
  have h₂ : MeasurePreserving (Prod.fst ∘ Prod.snd) (α.prod (β.prod γ)) β :=
    proj₁.comp proj₂
  have h₃ : MeasurePreserving (Prod.snd ∘ Prod.snd) (α.prod (β.prod γ)) γ :=
    proj₂.comp proj₂
  apply concentrates_prod
  · refine concentrates_of_weak (Upgrade.tight_singleton _) ?_
    exact push_converges (μ := α.prod (β.prod γ)) (observe p f) (three_meas hg hr hz)
      Prod.fst measurable_fst (weak_pull hg hwG h₁)
  · apply concentrates_prod
    · simp_rw [push_comp]
      refine concentrates_of_weak isTightMeasureSet_singleton ?_
      exact push_converges (μ := α.prod (β.prod γ)) (observe p f) (three_meas hg hr hz)
        (Prod.fst ∘ Prod.snd) (measurable_fst.comp measurable_snd) (weak_pull hr hwR h₂)
    · simp_rw [push_comp]
      refine concentrates_of_weak isTightMeasureSet_singleton ?_
      exact push_converges (μ := α.prod (β.prod γ)) (observe p f) (three_meas hg hr hz)
        (Prod.snd ∘ Prod.snd) (measurable_snd.comp measurable_snd) (weak_pull hz hwZ h₃)

set_option maxHeartbeats 1400000 in
/-- Joint weak convergence with exactly the marginal limit laws chosen by the caller. -/
theorem weak_product (hp : p ≠ ⊤)
    (hg : Measurable G) (hr : Measurable R) (hz : Measurable Z)
    (hreal : ∀ᵐ a ∂α, ∀ x : ℝ, ((G a).val x).im = 0)
    (hwG : Weak (fun _ q => analyticX q) α G)
    (hwR : Weak (fun _ q => Y p q) β R)
    {f : Fin k → Vague.Test} (hwZ : Weak (occ f) γ Z)
    (hfac : Factorization p f) :
    Weak (observe p f) (α.prod (β.prod γ)) (three G R Z) := by
  haveI := seq_second hp
  have h := JointCriterion.weak phase_separation
    (characteristic hp hg hr hz hreal hwG hwR hwZ hfac)
    (marginal_concentration hp hg hr hz hwG hwR hwZ)
  intro φ
  have hφ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h φ
  have he : (∫ x, φ x ∂(jointLaw α β γ hg hr hz).toMeasure) =
      ∫ ω, φ (three G R Z ω) ∂α.prod (β.prod γ) :=
    integral_map (three_meas hg hr hz).aemeasurable φ.continuous.measurable.aestronglyMeasurable
  rw [he] at hφ
  simpa only [population, empirical_real] using hφ

end CommonLaw

set_option maxHeartbeats 1500000 in
/-- The individual limit laws and asymptotic factorization of finite
projections imply the full independent limit of Theorem 2. -/
theorem of_factorization (_hp : 1 < p) (hf : p ≠ ⊤)
    (hEntire : Targets.EntireLimit) (hRank : Targets.RankedLimit p)
    (hOcc : Estimates.OccupancyLimit) {f : Fin k → Vague.Test}
    (hFactor : Factorization p f) : Targets.Joint p f := by
  obtain ⟨A,mA,α,hα,W,G,hG,hwG⟩ := hEntire
  obtain ⟨B,mB,β,hβ,R,hR,hwR⟩ := hRank
  obtain ⟨C,mC,γ,hγ,Z,hZ,hwZ⟩ := hOcc k f
  have h₁ : MeasurePreserving Prod.fst (α.prod (β.prod γ)) α := proj₁
  have h₂ : MeasurePreserving (Prod.fst ∘ Prod.snd) (α.prod (β.prod γ)) β :=
    proj₁.comp proj₂
  have h₃ : MeasurePreserving (Prod.snd ∘ Prod.snd) (α.prod (β.prod γ)) γ :=
    proj₂.comp proj₂
  exact ⟨A × B × C, inferInstance, α.prod (β.prod γ), inferInstance,
    W ∘ Prod.fst, G ∘ Prod.fst, R ∘ (Prod.fst ∘ Prod.snd), Z ∘ (Prod.snd ∘ Prod.snd),
    lift_integral h₁ hG, lift_ranked h₂ hR, lift_occupancy h₃ hZ,
    independent G R Z hG.2.1 hR.1 hZ.1,
    weak_product hf hG.2.1 hR.1 hZ.1 hG.2.2.1 hwG hwR hwZ hFactor⟩

theorem full_joint (hEntire : Targets.EntireLimit)
    (hRank : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p ≠ ⊤ → Targets.RankedLimit p)
    (hOcc : Estimates.OccupancyLimit)
    (hFactor : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p ≠ ⊤ →
      ∀ (k : ℕ) (f : Fin k → Vague.Test), Factorization p f) : Targets.JointLimit :=
  fun p _ hp hf k f =>
    of_factorization hp hf hEntire (hRank p hp hf) hOcc (hFactor p hp hf k f)

end Window.Joint
