import Window.FourierProduct
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# A tight characteristic-function criterion in finite dimensions

We first prove convergence against real trigonometric polynomials. We work
with the algebra of functions preserving all frequency-shifted convergence
tests, avoiding any normal-form choice for trigonometric polynomials.
-/

noncomputable section
open Filter Set MeasureTheory Complex
open scoped Topology ENNReal BoundedContinuousFunction ComplexConjugate
namespace Window.Characteristic
open Window.Fourier
variable {d : ℕ}
abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Law (d : ℕ) := ProbabilityMeasure (Vec d)
variable {ν : ℕ → Law d} {μ : Law d}

def chi (c x : Vec d) := wave (∑ i, c i * x i)

def CharConvergence (ν : ℕ → Law d) (μ : Law d) : Prop :=
  ∀ c, Tendsto (fun n => ∫ x, chi c x ∂(ν n).toMeasure)
    atTop (𝓝 (∫ x, chi c x ∂μ.toMeasure))

theorem chi_continuous (c : Vec d) : Continuous (chi c) := by unfold chi; fun_prop

theorem chi_add (a b x : Vec d) : chi (a+b) x = chi a x * chi b x := by
  simp only [chi, Pi.add_apply, add_mul, Finset.sum_add_distrib, wave_add]

theorem chi_neg (a x : Vec d) : chi (-a) x = conj (chi a x) := by
  simp only [chi, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, wave, Complex.ofReal_neg,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

@[simp] theorem chi_zero (x : Vec d) : chi 0 x = 1 := by simp [chi, wave]

private def Conv (ν : ℕ → Law d) (μ : Law d) (f : Vec d → ℂ) : Prop :=
  (∀ ρ : Law d, Integrable f ρ.toMeasure) ∧
    Tendsto (fun n => ∫ x, f x ∂(ν n).toMeasure)
      atTop (𝓝 (∫ x, f x ∂μ.toMeasure))

private theorem Conv.add {f g : Vec d → ℂ} (hf : Conv ν μ f) (hg : Conv ν μ g) :
    Conv ν μ (fun x => f x + g x) := by
  refine ⟨fun ρ => (hf.1 ρ).add (hg.1 ρ), ?_⟩
  simp_rw [integral_add (hf.1 _) (hg.1 _)]
  exact hf.2.add hg.2

private theorem Conv.scale {f : Vec d → ℂ} (z : ℂ) (hf : Conv ν μ f) :
    Conv ν μ (fun x => z * f x) := by
  refine ⟨fun ρ => (hf.1 ρ).const_mul z, ?_⟩
  simp_rw [integral_const_mul]
  exact hf.2.const_mul z

private def Good (ν : ℕ → Law d) (μ : Law d) (g : Vec d → ℂ) : Prop :=
  (∃ B : ℝ, ∀ x, ‖g x‖ ≤ B) ∧ ∀ c : Vec d, Conv ν μ (fun x => g x * chi c x)

private theorem Good.add {f g : Vec d → ℂ} (hf : Good ν μ f) (hg : Good ν μ g) :
    Good ν μ (fun x => f x + g x) := by
  obtain ⟨A,hA⟩ := hf.1
  obtain ⟨B,hB⟩ := hg.1
  exact ⟨⟨A+B,fun x => (norm_add_le _ _).trans (add_le_add (hA x) (hB x))⟩,
    fun c => by simp_rw [add_mul]; exact (hf.2 c).add (hg.2 c)⟩

private theorem Good.scale {f : Vec d → ℂ} (z : ℂ) (hf : Good ν μ f) :
    Good ν μ (fun x => z * f x) := by
  obtain ⟨B,hB⟩ := hf.1
  refine ⟨⟨‖z‖ * B, fun x => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)⟩, ?_⟩
  intro c
  simp_rw [mul_assoc]
  exact (hf.2 c).scale z

private theorem Good.shift {g : Vec d → ℂ} (hg : Good ν μ g) (a : Vec d) :
    Good ν μ (fun x => chi a x * g x) := by
  obtain ⟨B,hB⟩ := hg.1
  refine ⟨⟨B, fun x => by rw [norm_mul, chi, wave_norm, one_mul]; exact hB x⟩, ?_⟩
  intro c
  have he : (fun x => chi a x * g x * chi c x) = fun x => g x * chi (a+c) x := by
    funext x
    rw [chi_add]
    ring
  rw [he]
  exact hg.2 _

private theorem good_one (h : CharConvergence ν μ) : Good ν μ (fun _ => 1) := by
  refine ⟨⟨1,fun _ => le_of_eq norm_one⟩, fun c => ?_⟩
  simp only [one_mul]
  refine ⟨fun ρ => ?_, h c⟩
  apply (integrable_const (μ := ρ.toMeasure) (1 : ℝ)).mono'
    (chi_continuous c).aestronglyMeasurable
  exact Eventually.of_forall fun x => (wave_norm _).le

/-- Convergent test multipliers are closed under products by definition. -/
private def algebra (ν : ℕ → Law d) (μ : Law d) : Subalgebra ℝ C(Vec d, ℝ) where
  carrier := {f | ∀ g : Vec d → ℂ, Good ν μ g →
    Good ν μ (fun x => (f x : ℂ) * g x)}
  algebraMap_mem' r := fun _ hg => hg.scale (r:ℂ)
  zero_mem' := fun _ hg => hg.scale ((0:ℝ):ℂ)
  one_mem' := fun _ hg => hg.scale ((1:ℝ):ℂ)
  add_mem' := by
    intro a b ha hb g hg
    simp only [ContinuousMap.add_apply, Complex.ofReal_add, add_mul]
    exact (ha g hg).add (hb g hg)
  mul_mem' := by
    intro a b ha hb g hg
    simp only [ContinuousMap.mul_apply, Complex.ofReal_mul, mul_assoc]
    exact ha _ (hb g hg)

private def cosTest (c : Vec d) : C(Vec d, ℝ) :=
  ⟨fun x => (chi c x).re, Complex.continuous_re.comp (chi_continuous c)⟩

private def sinTest (c : Vec d) : C(Vec d, ℝ) :=
  ⟨fun x => (chi c x).im, Complex.continuous_im.comp (chi_continuous c)⟩

private theorem cos_mem (c : Vec d) : cosTest c ∈ algebra ν μ := by
  intro g hg
  have he : (fun x => (cosTest c x : ℂ) * g x) =
      fun x => (1/2:ℂ) * (chi c x * g x + chi (-c) x * g x) := by
    funext x
    rw [chi_neg, ← add_mul, Complex.add_conj]
    change ((chi c x).re : ℂ) * g x = _
    push_cast
    ring
  rw [he]
  exact ((hg.shift c).add (hg.shift (-c))).scale _

private theorem sin_mem (c : Vec d) : sinTest c ∈ algebra ν μ := by
  intro g hg
  have he : (fun x => (sinTest c x : ℂ) * g x) =
      fun x => (-I/2) * (chi c x * g x + (-1:ℂ) * (chi (-c) x * g x)) := by
    funext x
    rw [chi_neg, neg_one_mul, ← sub_eq_add_neg, ← sub_mul, Complex.sub_conj]
    change ((chi c x).im : ℂ) * g x = _
    push_cast
    linear_combination ((chi c x).im : ℂ) * g x * Complex.I_sq
  rw [he]
  exact ((hg.shift c).add ((hg.shift (-c)).scale (-1))).scale _

private theorem separates : (algebra ν μ).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hxy (funext h)
  let c : Vec d := fun j => if i = j then Real.pi / (x i - y i) else 0
  have hc : chi c x ≠ chi c y := by
    have he : (∑ j, c j * x j) = Real.pi + ∑ j, c j * y j := by
      simp only [c, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      have hne := sub_ne_zero.mpr hi
      field_simp
      ring
    unfold chi
    rw [he, wave_add, show wave Real.pi = -1 from Complex.exp_pi_mul_I, neg_one_mul]
    intro h
    have hh : (2:ℂ) * wave (∑ j, c j * y j) = 0 := by linear_combination -h
    exact (Complex.exp_ne_zero _) ((mul_eq_zero.mp hh).resolve_left (by norm_num))
  by_cases hre : (chi c x).re = (chi c y).re
  · exact ⟨sinTest c, ⟨sinTest c, sin_mem c, rfl⟩, fun h => hc (Complex.ext hre h)⟩
  · exact ⟨cosTest c, ⟨cosTest c, cos_mem c, rfl⟩, hre⟩

private theorem good_of_mem (h : CharConvergence ν μ) {f : C(Vec d, ℝ)}
    (hf : f ∈ algebra ν μ) : Good ν μ (fun x => (f x:ℂ)) := by
  simpa only [mul_one] using hf _ (good_one h)

private theorem tends_of_mem (h : CharConvergence ν μ) {f : C(Vec d, ℝ)}
    (hf : f ∈ algebra ν μ) :
    Tendsto (fun n => ∫ x, f x ∂(ν n).toMeasure)
      atTop (𝓝 (∫ x, f x ∂μ.toMeasure)) := by
  have hc := ((good_of_mem h hf).2 0).2
  simp only [chi_zero, mul_one, integral_complex_ofReal] at hc
  simpa only [Function.comp_apply, Complex.ofReal_re] using
    Complex.continuous_re.continuousAt.tendsto.comp hc

/-- A second real algebra allows approximation of a clipping function on
the full bounded range of a trigonometric approximant. -/
private def post (A : Subalgebra ℝ C(Vec d, ℝ)) (f : C(Vec d, ℝ)) :
    Subalgebra ℝ C(ℝ, ℝ) where
  carrier := {g | g.comp f ∈ A}
  algebraMap_mem' r := A.algebraMap_mem r
  zero_mem' := A.zero_mem
  one_mem' := A.one_mem
  add_mem' := fun ha hb => A.add_mem ha hb
  mul_mem' := fun ha hb => A.mul_mem ha hb

private theorem post_separates {A : Subalgebra ℝ C(Vec d, ℝ)} {f : C(Vec d, ℝ)}
    (hf : f ∈ A) : (post A f).SeparatesPoints := by
  intro x y hxy
  exact ⟨ContinuousMap.id ℝ, ⟨ContinuousMap.id ℝ, hf, rfl⟩, hxy⟩

private def clip (B : ℝ) : C(ℝ,ℝ) :=
  ⟨fun v => max (-B) (min B v), continuous_const.max (continuous_const.min continuous_id)⟩

private theorem clip_le (B : ℝ) (hB : 0 ≤ B) (x : ℝ) : ‖clip B x‖ ≤ B := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_close {B x y : ℝ} (hy : ‖y‖ ≤ B) :
    ‖clip B x - y‖ ≤ ‖x-y‖ := by
  simp only [Real.norm_eq_abs, abs_le] at hy
  change ‖max (-B) (min B x) - y‖ ≤ ‖x-y‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  have h := abs_le.mp (le_refl |x-y|)
  constructor
  · have hm : -|x-y| + y ≤ min B x :=
      le_min (by linarith [abs_nonneg (x-y)]) (by linarith)
    linarith [hm.trans (le_max_right (-B) (min B x))]
  · have hm : max (-B) (min B x) ≤ |x-y| + y :=
      max_le (by linarith [abs_nonneg (x-y)]) ((min_le_right _ _).trans (by linarith))
    linarith

/-- Approximate every bounded continuous function on a compact set by a
test whose integrals converge and whose global bound is independent of K. -/
theorem approximate (h : CharConvergence ν μ) (φ : Vec d →ᵇ ℝ) {K : Set (Vec d)}
    (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : Vec d →ᵇ ℝ, (∀ x, ‖ψ x‖ ≤ ‖φ‖ + δ) ∧
      (∀ x ∈ K, ‖ψ x - φ x‖ ≤ δ) ∧
      Tendsto (fun n => ∫ x, ψ x ∂(ν n).toMeasure)
        atTop (𝓝 (∫ x, ψ x ∂μ.toMeasure)) := by
  obtain ⟨f,hf,hf'⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      (separates (ν := ν) (μ := μ)) φ.toContinuousMap hK (half_pos hδ)
  obtain ⟨B,hB⟩ := (good_of_mem h hf).1
  obtain ⟨g,hg,hg'⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      (post_separates hf) (clip ‖φ‖) (isCompact_Icc (a := -B) (b := B)) (half_pos hδ)
  have hclose (x : Vec d) : ‖g (f x) - clip ‖φ‖ (f x)‖ < δ / 2 := by
    apply hg'
    have hx := hB x
    rw [Complex.norm_real, Real.norm_eq_abs] at hx
    exact abs_le.mp hx
  have hb (x : Vec d) : ‖g.comp f x‖ ≤ ‖φ‖ + δ := by
    change ‖g (f x)‖ ≤ _
    linarith [norm_sub_norm_le (g (f x)) (clip ‖φ‖ (f x)),
      clip_le ‖φ‖ (norm_nonneg _) (f x), hclose x]
  let ψ := BoundedContinuousFunction.mkOfBound (g.comp f) ((‖φ‖+δ)+(‖φ‖+δ))
    (fun x y => (dist_le_norm_add_norm _ _).trans (add_le_add (hb x) (hb y)))
  refine ⟨ψ, hb, fun x hx => ?_, tends_of_mem h (f := g.comp f) hg⟩
  change ‖g (f x) - φ x‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (clip ‖φ‖ (f x)) _).trans ?_
  have he := (clip_close (x := f x) (φ.norm_coe_le_norm x)).trans_lt (hf' x hx)
  linarith [hclose x]

private theorem integral_close (ρ : Law d) (φ ψ : Vec d →ᵇ ℝ)
    {K : Set (Vec d)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ x, ‖ψ x‖ ≤ ‖φ‖ + δ) (hnear : ∀ x ∈ K, ‖ψ x - φ x‖ ≤ δ)
    (htail : ρ.toMeasure Kᶜ ≤ ENNReal.ofReal (δ / (2 * ‖φ‖ + δ))) :
    dist (∫ x, φ x ∂ρ.toMeasure) (∫ x, ψ x ∂ρ.toMeasure) ≤ 2 * δ := by
  have h1 : ‖∫ x in K, ψ x - φ x ∂ρ.toMeasure‖ ≤ δ := by
    refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top ρ.toMeasure K) hnear).trans ?_
    exact mul_le_of_le_one_right hδ.le measureReal_le_one
  have ht : ρ.toMeasure.real Kᶜ ≤ δ / (2 * ‖φ‖ + δ) := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal (by positivity :
      0 ≤ δ / (2 * ‖φ‖ + δ))] using ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
  have h2 : ‖∫ x in Kᶜ, ψ x - φ x ∂ρ.toMeasure‖ ≤ δ := by
    refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top ρ.toMeasure Kᶜ)
      (C := 2 * ‖φ‖ + δ) ?_).trans ?_
    · intro x _
      exact (norm_sub_le _ _).trans (by linarith [hb x,φ.norm_coe_le_norm x])
    · have hp : 0 < 2 * ‖φ‖ + δ := by positivity
      exact (mul_le_mul_of_nonneg_left ht hp.le).trans (mul_div_cancel₀ δ hp.ne').le
  rw [dist_comm, dist_eq_norm, ← integral_sub (ψ.integrable _) (φ.integrable _),
    ← integral_add_compl (f := fun x => ψ x - φ x) hK.isClosed.measurableSet
      ((ψ.integrable _).sub (φ.integrable _))]
  exact (norm_add_le _ _).trans (by linarith)

/-- The proposed limit and every member of the sequence. -/
def laws (ν : ℕ → Law d) (μ : Law d) : Set (Measure (Vec d)) :=
  insert μ.toMeasure (range (fun n => (ν n).toMeasure))

/-- A multivariate characteristic-function criterion under explicit tightness. -/
theorem weak_of_tight (ht : IsTightMeasureSet (laws ν μ))
    (h : CharConvergence ν μ) : Tendsto ν atTop (𝓝 μ) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_
  intro φ
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/8
  have hδ : 0 < δ := by unfold δ; positivity
  have hρ : 0 < ENNReal.ofReal (δ / (2 * ‖φ‖ + δ)) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨K,hK,hprob⟩ :=
    IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht _ hρ
  obtain ⟨ψ,hb,hn,hψ⟩ := approximate h φ hK hδ
  have hμ := integral_close μ φ ψ hK hδ hb hn (hprob _ (Or.inl rfl))
  filter_upwards [Metric.tendsto_nhds.mp hψ δ hδ] with i hi
  have hν := integral_close (ν i) φ ψ hK hδ hb hn (hprob _ (Or.inr ⟨i,rfl⟩))
  refine (dist_triangle4_right _ _ (∫ f, ψ f ∂(ν i).toMeasure)
    (∫ f, ψ f ∂μ.toMeasure)).trans_lt ?_
  exact (add_lt_add_of_le_of_lt (add_le_add hν hμ) hi).trans (by unfold δ; linarith)

/-- A single uniform bound per coordinate suffices, with no independence assumption. -/
def SecondMoments (ν : ℕ → Law d) (μ : Law d) : Prop :=
  ∀ i : Fin d, ∃ C : ℝ, ∀ ρ ∈ laws ν μ,
    Integrable (fun x => (x i)^2) ρ ∧ (∫ x, (x i)^2 ∂ρ) ≤ C

theorem tight_of_second_moments (h : SecondMoments ν μ) :
    IsTightMeasureSet (laws ν μ) := by
  choose C hC using h
  let B := ∑ i, |C i|
  let energy := fun x : Vec d => ∑ i, (x i)^2
  have hb : 0 ≤ B := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr ?_
  intro ε hε
  obtain ⟨δ,hδ,hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  have h0 : δ 0 < ε := (ENNReal.le_tsum (f := δ) 0).trans_lt hsum
  let e := (δ 0).toReal
  have he : 0 < e := ENNReal.toReal_pos (hδ 0).ne' (h0.trans_le le_top).ne
  let R := (B+1)/e
  have hr : 0 < R := by unfold R; positivity
  refine ⟨Icc (fun _ : Fin d => -Real.sqrt R) (fun _ => Real.sqrt R), isCompact_Icc, ?_⟩
  intro ρ hρ
  haveI : IsProbabilityMeasure ρ := by
    rcases hρ with rfl | ⟨n,rfl⟩ <;> infer_instance
  have hsub : (Icc (fun _ : Fin d => -Real.sqrt R) (fun _ => Real.sqrt R))ᶜ ⊆
      {x : Vec d | R ≤ energy x} := by
    intro x hx
    change R ≤ energy x
    by_contra! hlt
    apply hx
    have hall (i : Fin d) : |x i| ≤ Real.sqrt R := by
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      exact (Finset.single_le_sum (f := fun i => (x i)^2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)).trans hlt.le
    exact ⟨fun i => (abs_le.mp (hall i)).1, fun i => (abs_le.mp (hall i)).2⟩
  have hi : Integrable energy ρ :=
    integrable_finset_sum _ (fun i _ => (hC i ρ hρ).1)
  have hmean : (∫ x, energy x ∂ρ) ≤ B := by
    unfold energy
    rw [integral_finset_sum _ (fun i _ => (hC i ρ hρ).1)]
    exact Finset.sum_le_sum fun i _ => (hC i ρ hρ).2.trans (le_abs_self _)
  have htail := (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)) hi R).trans hmean
  have hreal : ρ.real {x | R ≤ energy x} ≤ e := by
    apply le_of_mul_le_mul_left _ hr
    rw [show R * e = B + 1 from div_mul_cancel₀ _ he.ne']
    exact htail.trans (le_add_of_nonneg_right zero_le_one)
  refine (measure_mono hsub).trans (le_trans ?_ h0.le)
  rw [← ENNReal.ofReal_toReal (h0.trans_le le_top).ne,
    ← ofReal_measureReal (μ := ρ) (s := {x | R ≤ energy x})]
  exact ENNReal.ofReal_le_ofReal hreal

theorem weak_of_second_moments (ht : SecondMoments ν μ)
    (h : CharConvergence ν μ) : Tendsto ν atTop (𝓝 μ) :=
  weak_of_tight (tight_of_second_moments ht) h



/-- Integral formulation for random vectors. The input spaces are allowed
to depend on n, so this applies also to sequences of finite sample spaces. -/
theorem tests_of_second_moments
    {S : ℕ → Type} [∀ n, MeasurableSpace (S n)] {T : Type} [MeasurableSpace T]
    (ρ : ∀ n, Measure (S n)) [∀ n, IsProbabilityMeasure (ρ n)]
    (τ : Measure T) [IsProbabilityMeasure τ]
    (X : ∀ n, S n → Vec d) (Y : T → Vec d)
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hx2 : ∀ i : Fin d, ∃ C : ℝ, ∀ n,
      Integrable (fun ω => X n ω i ^ 2) (ρ n) ∧ (∫ ω, X n ω i ^ 2 ∂ρ n) ≤ C)
    (hy2 : ∀ i : Fin d, Integrable (fun ω => Y ω i ^ 2) τ)
    (h : ∀ c, Tendsto (fun n => ∫ ω, chi c (X n ω) ∂ρ n)
      atTop (𝓝 (∫ ω, chi c (Y ω) ∂τ)))
    (ψ : Vec d →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, ψ (X n ω) ∂ρ n)
      atTop (𝓝 (∫ ω, ψ (Y ω) ∂τ)) := by
  let ν : ℕ → Law d := fun n =>
    ⟨(ρ n).map (X n), isProbabilityMeasure_map (hX n).aemeasurable⟩
  let μ : Law d := ⟨τ.map Y, isProbabilityMeasure_map hY.aemeasurable⟩
  have ht : SecondMoments ν μ := by
    intro i
    obtain ⟨C,hC⟩ := hx2 i
    let g := fun x : Vec d => x i ^ 2
    have hg : Measurable g := (measurable_pi_apply i).pow_const (2:ℕ)
    refine ⟨max C (∫ ω, Y ω i ^ 2 ∂τ), ?_⟩
    rintro _ (rfl | ⟨n,rfl⟩)
    · refine ⟨(integrable_map_measure hg.aestronglyMeasurable hY.aemeasurable).mpr (hy2 i), ?_⟩
      exact (integral_map hY.aemeasurable hg.aestronglyMeasurable).trans_le (le_max_right _ _)
    · refine ⟨(integrable_map_measure hg.aestronglyMeasurable
        (hX n).aemeasurable).mpr (hC n).1, ?_⟩
      exact (integral_map (hX n).aemeasurable hg.aestronglyMeasurable).trans_le
        ((hC n).2.trans (le_max_left _ _))
  have hc : CharConvergence ν μ := by
    intro c
    change Tendsto (fun n => ∫ x, chi c x ∂(ρ n).map (X n)) atTop
      (𝓝 (∫ x, chi c x ∂τ.map Y))
    rw [integral_map hY.aemeasurable (chi_continuous c).aestronglyMeasurable]
    exact (h c).congr' (Eventually.of_forall fun n =>
      (integral_map (hX n).aemeasurable (chi_continuous c).aestronglyMeasurable).symm)
  have hw := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (weak_of_second_moments ht hc) ψ
  have hm := ψ.continuous.measurable
  rw [← integral_map hY.aemeasurable hm.aestronglyMeasurable]
  exact hw.congr' (Eventually.of_forall fun n =>
    integral_map (hX n).aemeasurable hm.aestronglyMeasurable)

end Window.Characteristic
