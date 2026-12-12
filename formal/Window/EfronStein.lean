import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Integration
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Variance
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
An Efron--Stein deletion inequality for arbitrary finite families of
independent coordinates. The competitors can be any square-integrable
functions measurable with respect to all coordinates other than the
deleted one. The arguments concern genuine Bochner integrals on a
probability space. No countability of coordinate values is required.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal MeasureTheory ProbabilityTheory Classical
namespace Window.EfronStein
variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {a b d : MeasurableSpace Ω} {F G : Ω → ℝ}

/-- Rectangles generate the joint information of two sub-sigma-fields. -/
private def boxes (a b : MeasurableSpace Ω) :=
  {s : Set Ω | ∃ A B, MeasurableSet[a] A ∧ MeasurableSet[b] B ∧ s = A ∩ B}

private theorem boxes_pi (a b : MeasurableSpace Ω) : IsPiSystem (boxes a b) := by
  rintro _ ⟨A,B,hA,hB,rfl⟩ _ ⟨C,D,hC,hD,rfl⟩ _
  exact ⟨A ∩ C, B ∩ D,hA.inter hC,hB.inter hD,inter_inter_inter_comm A B C D⟩

private theorem boxes_sup (a b : MeasurableSpace Ω) :
    a ⊔ b = MeasurableSpace.generateFrom (boxes a b) := by
  apply le_antisymm
  · refine sup_le (fun A hA => ?_) (fun B hB => ?_)
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨A,univ,hA,MeasurableSet.univ,(inter_univ A).symm⟩
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨univ,B,MeasurableSet.univ,hB,(univ_inter B).symm⟩
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨A,B,hA,hB,rfl⟩
    exact ((show a ≤ a ⊔ b from le_sup_left) _ hA).inter
      ((show b ≤ a ⊔ b from le_sup_right) _ hB)

/-- A variable defined without coordinate b remains unchanged on average
when restricted to a measurable event in that coordinate. -/
private theorem restrict_independent (hd : d ≤ m₀) (hb : b ≤ m₀)
    (hs : Measurable[d] G) (hi : Integrable G μ) (hind : Indep d b μ)
    {A B : Set Ω} (hA : MeasurableSet[d] A) (hB : MeasurableSet[b] B) :
    (∫ ω in A ∩ B, G ω ∂μ) = (∫ ω in A, G ω ∂μ) * μ.real B := by
  letI : MeasurableSpace Ω := m₀
  let f := A.indicator G
  let g := B.indicator (fun _ => (1:ℝ))
  have hf : Measurable[d] f := hs.indicator hA
  have hg : Measurable[b] g := measurable_const.indicator hB
  have hfg : IndepFun f g μ := by
    refine (IndepFun_iff f g μ).mpr ?_
    intro S T hS hT
    exact (Indep_iff _ _ _).mp hind S T (hf.comap_le _ hS) (hg.comap_le _ hT)
  have hmul : (fun ω => f ω * g ω) = (A ∩ B).indicator G := by
    funext ω
    by_cases h₁ : ω ∈ A <;> by_cases h₂ : ω ∈ B <;> simp [f,g,indicator,h₁,h₂]
  have he := hfg.integral_mul' (hi.indicator (hd _ hA)).aestronglyMeasurable
    ((integrable_const (1:ℝ)).indicator (hb _ hB)).aestronglyMeasurable
  rw [hmul,integral_indicator ((hd _ hA).inter (hb _ hB))] at he
  rw [he]
  unfold f g
  rw [integral_indicator (hd _ hA),integral_indicator_const 1 (hb _ hB),smul_eq_mul,mul_one]

/-- The added field is independent of all information available to G.
The tower of projections of G thus stays flat at the added coordinate. -/
theorem conditional_unchanged (ha : a ≤ d) (hd : d ≤ m₀) (hb : b ≤ m₀)
    (hG : Measurable[d] G) (hi : Integrable G μ) (hind : Indep d b μ) :
    μ[G | a] =ᵐ[μ] μ[G | a ⊔ b] := by
  letI : MeasurableSpace Ω := m₀
  have h₁ := ha.trans hd
  have h₂ : a ⊔ b ≤ m₀ := sup_le h₁ hb
  let P := μ[G | a]
  have hP : StronglyMeasurable[a] P := stronglyMeasurable_condExp
  have hpi : Integrable P μ := integrable_condExp
  refine ae_eq_condExp_of_forall_setIntegral_eq h₂ hi
    (fun _ _ _ => hpi.integrableOn) ?_ (hP.mono (show a ≤ a ⊔ b from le_sup_left)).aestronglyMeasurable
  suffices hall : ∀ s : Set Ω, MeasurableSet[a ⊔ b] s →
      (∫ ω in s, P ω ∂μ) = ∫ ω in s, G ω ∂μ from fun s hs _ => hall s hs
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ => (∫ ω in s, P ω ∂μ) = ∫ ω in s, G ω ∂μ)
    (boxes_sup a b) (boxes_pi a b) ?_ ?_ ?_ ?_
  · simp
  · rintro _ ⟨A,B,hA,hB,rfl⟩
    rw [restrict_independent hd hb (hP.mono ha).measurable hpi hind (ha _ hA) hB,
      restrict_independent hd hb hG hi hind (ha _ hA) hB]
    exact congrArg (· * μ.real B) (setIntegral_condExp h₁ hi hA)
  · intro s hs ih
    have hp : (∫ ω, P ω ∂μ) = ∫ ω, G ω ∂μ := integral_condExp h₁
    have he := integral_add_compl (h₂ s hs) hpi
    rw [ih,hp,← integral_add_compl (h₂ s hs) hi] at he
    exact add_left_cancel he
  · intro s hs hm he
    rw [integral_iUnion (fun j => h₂ _ (hm j)) hs hpi.integrableOn,
      integral_iUnion (fun j => h₂ _ (hm j)) hs hi.integrableOn]
    exact tsum_congr he

/-- L² energy of a conditional expectation. -/
private def energy (μ : Measure Ω) (a : MeasurableSpace Ω) (F : Ω → ℝ) :=
  ∫ ω, (μ[F | a] ω)^2 ∂μ

private theorem projection_pair (ha : a ≤ b) (hb : b ≤ m₀) (hF : MemLp F 2 μ) :
    (∫ ω, μ[F | a] ω * μ[F | b] ω ∂μ) = energy μ a F := by
  letI : MeasurableSpace Ω := m₀
  let P := μ[F | a]
  let Q := μ[F | b]
  have hp : MemLp P 2 μ := hF.condExp
  have hq : MemLp Q 2 μ := hF.condExp
  have hs : StronglyMeasurable[a] P := stronglyMeasurable_condExp
  have ht : μ[Q | a] =ᵐ[μ] P := condExp_condExp_of_le ha hb
  have hfg : μ[P*Q | a] =ᵐ[μ] P * μ[Q | a] :=
    condExp_mul_of_stronglyMeasurable_left hs (hp.integrable_mul hq)
      (hq.integrable one_le_two)
  refine (integral_condExp (μ := μ) (f := P*Q) (ha.trans hb)).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [hfg,ht] with ω he he'
  change μ[P*Q | a] ω = (P ω)^2
  rw [he, Pi.mul_apply, he', pow_two]

private theorem energy_step (ha : a ≤ b) (hb : b ≤ m₀) (hF : MemLp F 2 μ) :
    energy μ b F - energy μ a F =
      ∫ ω, (μ[F | b] ω - μ[F | a] ω)^2 ∂μ := by
  letI : MeasurableSpace Ω := m₀
  let P := μ[F | a]
  let Q := μ[F | b]
  have hp : MemLp P 2 μ := hF.condExp
  have hq : MemLp Q 2 μ := hF.condExp
  have hpq : Integrable (fun ω => P ω * Q ω) μ := hp.integrable_mul hq
  have hsum : Integrable (fun ω => Q ω ^ 2 + P ω ^ 2) μ :=
    hq.integrable_sq.add hp.integrable_sq
  have he (ω : Ω) : (Q ω-P ω)^2 = Q ω^2 + P ω^2 - 2*(P ω * Q ω) := by ring
  change _ = ∫ ω, (Q ω-P ω)^2 ∂μ
  simp_rw [he]
  rw [integral_sub hsum (hpq.const_mul _), integral_add hq.integrable_sq hp.integrable_sq,
    integral_const_mul]
  have hx : (∫ ω, P ω * Q ω ∂μ) = energy μ a F := projection_pair ha hb hF
  rw [hx]
  change energy μ b F - energy μ a F =
    energy μ b F + energy μ a F - 2 * energy μ a F
  ring

private theorem energy_mono (ha : a ≤ b) (hb : b ≤ m₀) (hF : MemLp F 2 μ) :
    energy μ a F ≤ energy μ b F := by
  rw [← sub_nonneg,energy_step ha hb hF]
  exact integral_nonneg fun _ => sq_nonneg _

private theorem energy_ambient (hF : MemLp F 2 μ) :
    energy μ m₀ F = ∫ ω, (F ω)^2 ∂μ := by
  have he : μ[F | m₀] =ᵐ[μ] F := condExp_of_aestronglyMeasurable'
    le_rfl hF.aestronglyMeasurable (hF.integrable one_le_two)
  exact integral_congr_ae (he.mono fun _ heq => congrArg (· ^ 2) heq)

/-- Revealing one coordinate increases the squared projection norm by
at most the squared distance to any deletion competitor. -/
private theorem reveal (ha : a ≤ d) (hd : d ≤ m₀) (hb : b ≤ m₀)
    (hm : Measurable[d] G) (hind : Indep d b μ)
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    energy μ (a ⊔ b) F - energy μ a F ≤ ∫ ω, (F ω - G ω)^2 ∂μ := by
  letI : MeasurableSpace Ω := m₀
  have hj := sup_le (ha.trans hd) hb
  have hs : a ≤ a ⊔ b := le_sup_left
  have hi := hF.integrable one_le_two
  have hg := hG.integrable one_le_two
  have flat := conditional_unchanged ha hd hb hm hg hind
  have hstep : energy μ (a ⊔ b) F - energy μ a F =
      energy μ (a ⊔ b) (F-G) - energy μ a (F-G) := by
    rw [energy_step hs hj hF,energy_step hs hj (hF.sub hG)]
    apply integral_congr_ae
    filter_upwards [condExp_sub hi hg (a ⊔ b),condExp_sub hi hg a,flat] with ω h1 h2 h3
    rw [h1,h2,Pi.sub_apply,Pi.sub_apply,h3]
    ring
  rw [hstep]
  have hn : 0 ≤ energy μ a (F-G) := integral_nonneg fun _ => sq_nonneg _
  exact (sub_le_self _ hn).trans
    ((energy_mono hj le_rfl (hF.sub hG)).trans_eq (energy_ambient (hF.sub hG)))

variable {ι : Type*}

/-- The sigma-field generated by all but one of the coordinates. -/
def others (m : ι → MeasurableSpace Ω) (i : ι) : MeasurableSpace Ω :=
  ⨆ j ∈ {j | j ≠ i}, m j

private theorem accumulate {m : ι → MeasurableSpace Ω} (hsub : ∀ i, m i ≤ m₀)
    (hind : iIndep m μ) (hF : MemLp F 2 μ)
    {Z : ι → Ω → ℝ} (hZ : ∀ i, MemLp (Z i) 2 μ)
    (hz : ∀ i, Measurable[others m i] (Z i)) (s : Finset ι) :
    energy μ (⨆ j ∈ (s : Set ι), m j) F - energy μ ⊥ F ≤
      ∑ i ∈ s, ∫ ω, (F ω - Z i ω)^2 ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let A := ⨆ j ∈ (s : Set ι), m j
    have ha : A ≤ others m i := by
      refine iSup₂_le fun j hj => le_iSup₂_of_le j ?_ le_rfl
      exact fun he => hi (he ▸ hj)
    have hd : others m i ≤ m₀ := iSup₂_le fun j _ => hsub j
    have hdis : Disjoint {j | j ≠ i} {i} := by simp
    have hdi := indep_iSup_of_disjoint hsub hind hdis
    rw [iSup_singleton] at hdi
    have he := reveal ha hd (hsub i) (hz i) hdi hF (hZ i)
    rw [Finset.coe_insert,iSup_insert,sup_comm,Finset.sum_insert hi]
    rw [← sub_add_sub_cancel _ (energy μ A F)]
    exact add_le_add he ih

/-- Real deletion inequality for an arbitrary finite independent family of
sub-sigma-fields. Measurability of F uses all the coordinates jointly. -/
theorem real_deletion [Fintype ι] {m : ι → MeasurableSpace Ω}
    (hsub : ∀ i, m i ≤ m₀) (hind : iIndep m μ)
    (hF : MemLp F 2 μ) (hf : Measurable[⨆ i, m i] F)
    {Z : ι → Ω → ℝ} (hZ : ∀ i, MemLp (Z i) 2 μ)
    (hz : ∀ i, Measurable[others m i] (Z i)) :
    (∫ ω, (F ω - ∫ η, F η ∂μ)^2 ∂μ) ≤ ∑ i, ∫ ω, (F ω - Z i ω)^2 ∂μ := by
  have he := accumulate hsub hind hF hZ hz Finset.univ
  have hs : (⨆ i, m i) ≤ m₀ := iSup_le hsub
  have hf' : μ[F | ⨆ i, m i] = F :=
    condExp_of_stronglyMeasurable hs hf.stronglyMeasurable (hF.integrable one_le_two)
  have hu : (⨆ j ∈ (↑(Finset.univ : Finset ι) : Set ι), m j) = ⨆ i, m i := by simp
  rw [hu,energy_step bot_le hs hF, hf',condExp_bot] at he
  exact he

omit [IsProbabilityMeasure μ] in
/-- The squared norm convention for complex variance is E|F−EF|². -/
private theorem squares {X : Ω → ℂ} (hX : MemLp X 2 μ) :
    (∫ ω, ‖X ω‖^2 ∂μ) =
      (∫ ω, (X ω).re^2 ∂μ) + ∫ ω, (X ω).im^2 ∂μ := by
  have hr : Integrable (fun ω => (X ω).re^2) μ := hX.re.integrable_sq
  have hi : Integrable (fun ω => (X ω).im^2) μ := hX.im.integrable_sq
  rw [← integral_add hr hi]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [Complex.sq_norm,Complex.normSq_apply,pow_two,pow_two]

/-- Complex Efron--Stein inequality with deletion competitors.
The variance coefficient is one, with no resampling factor. -/
theorem deletion [Fintype ι] {m : ι → MeasurableSpace Ω}
    (hsub : ∀ i, m i ≤ m₀) (hind : iIndep m μ)
    {X : Ω → ℂ} (hX : MemLp X 2 μ) (hx : Measurable[⨆ i, m i] X)
    {Z : ι → Ω → ℂ} (hZ : ∀ i, MemLp (Z i) 2 μ)
    (hz : ∀ i, Measurable[others m i] (Z i)) :
    (∫ ω, ‖X ω - ∫ η, X η ∂μ‖^2 ∂μ) ≤ ∑ i, ∫ ω, ‖X ω - Z i ω‖^2 ∂μ := by
  have hi := hX.integrable one_le_two
  have he : (∫ ω, ‖X ω - ∫ η, X η ∂μ‖^2 ∂μ) =
      (∫ ω, ((X ω).re - ∫ η, (X η).re ∂μ)^2 ∂μ) +
        ∫ ω, ((X ω).im - ∫ η, (X η).im ∂μ)^2 ∂μ := by
    have hc : MemLp (fun ω => X ω - ∫ η, X η ∂μ) 2 μ := hX.sub (memLp_const _)
    have hre : (∫ η, (X η).re ∂μ) = (∫ η, X η ∂μ).re := integral_re hi
    have him : (∫ η, (X η).im ∂μ) = (∫ η, X η ∂μ).im := integral_im hi
    rw [squares hc, hre, him]
    simp only [Complex.sub_re, Complex.sub_im]
  have hd (i : ι) : (∫ ω, ‖X ω - Z i ω‖^2 ∂μ) =
      (∫ ω, ((X ω).re - (Z i ω).re)^2 ∂μ) +
        ∫ ω, ((X ω).im - (Z i ω).im)^2 ∂μ := by
    have hc : MemLp (fun ω => X ω - Z i ω) 2 μ := hX.sub (hZ i)
    rw [squares hc]
    simp only [Complex.sub_re,Complex.sub_im]
  rw [he]
  simp_rw [hd, Finset.sum_add_distrib]
  apply add_le_add
  · exact real_deletion hsub hind hX.re (Complex.measurable_re.comp hx)
      (Z := fun i ω => (Z i ω).re) (fun i => (hZ i).re)
      (fun i => Complex.measurable_re.comp (hz i))
  · exact real_deletion hsub hind hX.im (Complex.measurable_im.comp hx)
      (Z := fun i ω => (Z i ω).im) (fun i => (hZ i).im)
      (fun i => Complex.measurable_im.comp (hz i))

/-- Observable version for arbitrary measurable coordinate spaces.
The i-th deletion rule receives only the other coordinates, as a dependent
tuple, which ensures that it cannot inspect the deleted coordinate. -/
theorem independent_coordinates [Fintype ι] {α : ι → Type*}
    [mα : ∀ i, MeasurableSpace (α i)] (X : (i : ι) → Ω → α i)
    (hmeas : ∀ i, Measurable[m₀] (X i)) (hind : iIndepFun X μ)
    (f : ((i : ι) → α i) → ℂ) (hf : Measurable f)
    (hf2 : MemLp (fun ω => f (fun i => X i ω)) 2 μ)
    (g : (j : ι) → ((i : {i : ι // i ≠ j}) → α i.val) → ℂ) (hg : ∀ j, Measurable (g j))
    (hg2 : ∀ j, MemLp (fun ω => g j (fun i => X i.val ω)) 2 μ) :
    (∫ ω, ‖f (fun i => X i ω) - ∫ η, f (fun i => X i η) ∂μ‖^2 ∂μ) ≤
      ∑ j, ∫ ω, ‖f (fun i => X i ω) - g j (fun i => X i.val ω)‖^2 ∂μ := by
  let m (i : ι) := MeasurableSpace.comap (X i) (mα i)
  have hsub : ∀ i, m i ≤ m₀ := fun i => (hmeas i).comap_le
  have hfull : Measurable[⨆ i, m i] (fun ω i => X i ω) :=
    @measurable_pi_lambda Ω ι α (⨆ i, m i) mα _
      (fun i => measurable_iff_comap_le.mpr (le_iSup m i))
  have hold (j : ι) : Measurable[others m j]
      (fun ω (i : {i : ι // i ≠ j}) => X i.val ω) :=
    @measurable_pi_lambda Ω _ _ (others m j) _ _ fun i => measurable_iff_comap_le.mpr
      (le_iSup₂_of_le i.val i.property le_rfl)
  exact deletion hsub hind.iIndep hf2 (hf.comp hfull)
    (Z := fun j ω => g j (fun i => X i.val ω)) hg2 (fun j => (hg j).comp (hold j))

section Product

variable [Fintype ι] {α : ι → Type*} [mα : ∀ i, MeasurableSpace (α i)]
    (ν : (i : ι) → Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)]

/-- Independence of the canonical projections on a finite product. -/
theorem independent_projections :
    iIndepFun (fun i (ω : ∀ i, α i) => ω i) (Measure.pi ν) := by
  rw [← Measure.infinitePi_eq_pi ν]
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S U h => ?_
  have he : (⋂ i ∈ S, (fun ω : (i : ι) → α i => ω i) ⁻¹' U i) =
      (↑S : Set ι).pi U := by
    ext ω
    simp only [mem_iInter, mem_preimage, Set.mem_pi, Finset.mem_coe]
  rw [he, Measure.infinitePi_pi ν h]
  apply Finset.prod_congr rfl
  intro i hi
  have hi' : (fun ω : (i : ι) → α i => ω i) ⁻¹' U i =
      (↑({i} : Finset ι) : Set ι).pi U := by
    ext ω
    simp [Set.mem_pi]
  rw [hi', Measure.infinitePi_pi ν (fun j hj => h _ ((Finset.singleton_subset_iff.mpr hi) hj)),
    Finset.prod_singleton]

set_option maxHeartbeats 1200000 in
/-- Deletion inequality on the finite product of arbitrary probability spaces.
The integrals on the right are taken on the same product as the variance.
The j-th competitor receives exactly the tuple indexed by i ≠ j. -/
theorem product_deletion
    (f : ((i : ι) → α i) → ℂ) (hf : Measurable f)
    (hf2 : MemLp f 2 (Measure.pi ν))
    (g : (j : ι) → ((i : {i : ι // i ≠ j}) → α i.val) → ℂ) (hg : ∀ j, Measurable (g j))
    (hg2 : ∀ j, MemLp (fun ω : (i : ι) → α i => g j (fun i => ω i.val)) 2 (Measure.pi ν)) :
    (∫ ω, ‖f ω - ∫ η, f η ∂Measure.pi ν‖^2 ∂Measure.pi ν) ≤
      ∑ j, ∫ ω, ‖f ω - g j (fun i => ω i.val)‖^2 ∂Measure.pi ν :=
  independent_coordinates (ι := ι) (α := α) (μ := Measure.pi ν)
    (fun i (ω : ∀ i, α i) => ω i) (fun i => measurable_pi_apply i)
    (independent_projections ν) f hf hf2 g hg hg2




variable [DecidableEq ι]

/-- Forgetting j pushes the product law to the product of remaining marginals. -/
theorem measurePreserving_delete (j : ι) :
    MeasurePreserving
      (fun (ω : ∀ i, α i) (i : {i : ι // i ≠ j}) => ω i.val)
      (Measure.pi ν) (Measure.pi (fun i : {i : ι // i ≠ j} => ν i.val)) := by
  have hh := measurePreserving_piEquivPiSubtypeProd ν (fun i => i ≠ j)
  have hp : MeasurePreserving Prod.fst
      ((Measure.pi fun i : {i : ι // i ≠ j} => ν i.val).prod
        (Measure.pi fun i : {i : ι // ¬ i ≠ j} => ν i.val))
      (Measure.pi fun i : {i : ι // i ≠ j} => ν i.val) :=
    ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  exact hp.comp hh

set_option maxHeartbeats 1600000 in
/-- The full finite-product inequality for L² variables. No separate everywhere
measurability hypotheses occur here. Each competitor is assumed in L² only
under the law of its own deleted-coordinate tuple. -/
theorem efron_stein
    (f : ((i : ι) → α i) → ℂ) (hf : MemLp f 2 (Measure.pi ν))
    (g : (j : ι) → ((i : {i : ι // i ≠ j}) → α i.val) → ℂ)
    (hg : ∀ j, MemLp (g j) 2 (Measure.pi fun i : {i : ι // i ≠ j} => ν i.val)) :
    (∫ ω, ‖f ω - ∫ η, f η ∂Measure.pi ν‖^2 ∂Measure.pi ν) ≤
      ∑ j, ∫ ω, ‖f ω - g j (fun i => ω i.val)‖^2 ∂Measure.pi ν := by
  let f' := hf.aestronglyMeasurable.mk f
  let g' := fun j => (hg j).aestronglyMeasurable.mk (g j)
  have hf' : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg' : ∀ j, Measurable (g' j) :=
    fun j => (hg j).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he : f =ᵐ[Measure.pi ν] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hg2 (j : ι) :
      MemLp (fun ω : (i : ι) → α i => g' j (fun i => ω i.val)) 2 (Measure.pi ν) :=
    ((hg j).ae_eq (hg j).aestronglyMeasurable.ae_eq_mk).comp_measurePreserving
      (measurePreserving_delete ν j)
  refine le_trans ?_ ((product_deletion ν f' hf' (hf.ae_eq he) g' hg' hg2).trans ?_)
  · apply le_of_eq
    rw [integral_congr_ae he]
    exact integral_congr_ae (he.mono fun ω hω => by dsimp only; rw [hω])
  · refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
    have hj := (measurePreserving_delete ν j).quasiMeasurePreserving.ae_eq_comp
      (hg j).aestronglyMeasurable.ae_eq_mk
    apply integral_congr_ae
    filter_upwards [he,hj] with ω hω hjω
    change g j (fun i => ω i.val) = g' j (fun i => ω i.val) at hjω
    rw [hω,hjω]

end Product

end Window.EfronStein
