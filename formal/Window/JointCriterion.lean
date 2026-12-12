import Window.JointData
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Characteristic functions from separating families

The frequency-shift argument extends the finite-dimensional criterion to
any separating space of real continuous observables. A compact set for the
limit and eventual concentration on each of its open neighborhoods suffice.
-/

noncomputable section
open Filter Set MeasureTheory Complex
open scoped Topology ENNReal BoundedContinuousFunction ComplexConjugate
namespace Window.JointCriterion
open Window.Fourier
variable {S : Type} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  {ν : ℕ → ProbabilityMeasure S} {μ : ProbabilityMeasure S}
  {Θ : Submodule ℝ C(S, ℝ)}

private def chi (c : Θ) (x : S) := wave (c.val x)

def Converges (Θ : Submodule ℝ C(S,ℝ)) (ν : ℕ → ProbabilityMeasure S)
    (μ : ProbabilityMeasure S) : Prop :=
  ∀ c : Θ, Tendsto (fun n => ∫ x, wave (c.val x) ∂(ν n).toMeasure)
    atTop (𝓝 (∫ x, wave (c.val x) ∂μ.toMeasure))

omit [MeasurableSpace S] [BorelSpace S] in
private theorem chi_continuous (c : Θ) : Continuous (chi c) :=
  wave_continuous.comp c.val.continuous

omit [MeasurableSpace S] [BorelSpace S] in
private theorem chi_add (a b : Θ) (x : S) : chi (a+b) x = chi a x * chi b x :=
  wave_add _ _

omit [MeasurableSpace S] [BorelSpace S] in
private theorem chi_neg (a : Θ) (x : S) : chi (-a) x = conj (chi a x) := by
  change wave (-(a.val x)) = conj (wave (a.val x))
  simp only [wave, Complex.ofReal_neg, neg_mul, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, mul_neg]

omit [MeasurableSpace S] [BorelSpace S] in
@[simp] private theorem chi_zero (x : S) : chi (Θ := Θ) 0 x = 1 := by
  change wave 0 = 1
  simp [wave]

private def Conv (ν : ℕ → ProbabilityMeasure S) (μ : ProbabilityMeasure S) (f : S → ℂ) : Prop :=
  (∀ ρ : ProbabilityMeasure S, Integrable f ρ.toMeasure) ∧
    Tendsto (fun n => ∫ x, f x ∂(ν n).toMeasure)
      atTop (𝓝 (∫ x, f x ∂μ.toMeasure))

omit [TopologicalSpace S] [BorelSpace S] in
private theorem Conv.add {f g : S → ℂ} (hf : Conv ν μ f) (hg : Conv ν μ g) :
    Conv ν μ (fun x => f x + g x) := by
  refine ⟨fun ρ => (hf.1 ρ).add (hg.1 ρ), ?_⟩
  simp_rw [integral_add (hf.1 _) (hg.1 _)]
  exact hf.2.add hg.2

omit [TopologicalSpace S] [BorelSpace S] in
private theorem Conv.scale {f : S → ℂ} (z : ℂ) (hf : Conv ν μ f) :
    Conv ν μ (fun x => z * f x) := by
  refine ⟨fun ρ => (hf.1 ρ).const_mul z, ?_⟩
  simp_rw [integral_const_mul]
  exact hf.2.const_mul z

private def Good (Θ : Submodule ℝ C(S,ℝ)) (ν : ℕ → ProbabilityMeasure S) (μ : ProbabilityMeasure S) (g : S → ℂ) : Prop :=
  (∃ B : ℝ, ∀ x, ‖g x‖ ≤ B) ∧ ∀ c : Θ, Conv ν μ (fun x => g x * chi c x)

omit [BorelSpace S] in
private theorem Good.add {f g : S → ℂ} (hf : Good Θ ν μ f) (hg : Good Θ ν μ g) :
    Good Θ ν μ (fun x => f x + g x) := by
  obtain ⟨A,hA⟩ := hf.1
  obtain ⟨B,hB⟩ := hg.1
  exact ⟨⟨A+B,fun x => (norm_add_le _ _).trans (add_le_add (hA x) (hB x))⟩,
    fun c => by simp_rw [add_mul]; exact (hf.2 c).add (hg.2 c)⟩

omit [BorelSpace S] in
private theorem Good.scale {f : S → ℂ} (z : ℂ) (hf : Good Θ ν μ f) :
    Good Θ ν μ (fun x => z * f x) := by
  obtain ⟨B,hB⟩ := hf.1
  refine ⟨⟨‖z‖ * B, fun x => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)⟩, ?_⟩
  intro c
  simp_rw [mul_assoc]
  exact (hf.2 c).scale z

omit [BorelSpace S] in
private theorem Good.shift {g : S → ℂ} (hg : Good Θ ν μ g) (a : Θ) :
    Good Θ ν μ (fun x => chi a x * g x) := by
  obtain ⟨B,hB⟩ := hg.1
  refine ⟨⟨B, fun x => by rw [norm_mul, chi, wave_norm, one_mul]; exact hB x⟩, ?_⟩
  intro c
  have he : (fun x => chi a x * g x * chi c x) = fun x => g x * chi (a+c) x := by
    funext x
    rw [chi_add]
    ring
  rw [he]
  exact hg.2 _

private theorem good_one (h : Converges Θ ν μ) : Good Θ ν μ (fun _ => 1) := by
  refine ⟨⟨1,fun _ => le_of_eq norm_one⟩, fun c => ?_⟩
  simp only [one_mul]
  refine ⟨fun ρ => ?_, h c⟩
  apply (integrable_const (μ := ρ.toMeasure) (1 : ℝ)).mono'
    (chi_continuous c).aestronglyMeasurable
  exact Eventually.of_forall fun x => (wave_norm _).le

/-- Convergent test multipliers are closed under products by definition. -/
private def algebra (Θ : Submodule ℝ C(S,ℝ)) (ν : ℕ → ProbabilityMeasure S) (μ : ProbabilityMeasure S) : Subalgebra ℝ C(S, ℝ) where
  carrier := {f | ∀ g : S → ℂ, Good Θ ν μ g →
    Good Θ ν μ (fun x => (f x : ℂ) * g x)}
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

private def cosTest (c : Θ) : C(S, ℝ) :=
  ⟨fun x => (chi c x).re, Complex.continuous_re.comp (chi_continuous c)⟩

private def sinTest (c : Θ) : C(S, ℝ) :=
  ⟨fun x => (chi c x).im, Complex.continuous_im.comp (chi_continuous c)⟩

omit [BorelSpace S] in
private theorem cos_mem (c : Θ) : cosTest c ∈ algebra Θ ν μ := by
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

omit [BorelSpace S] in
private theorem sin_mem (c : Θ) : sinTest c ∈ algebra Θ ν μ := by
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

def Separates (Θ : Submodule ℝ C(S,ℝ)) : Prop :=
  ∀ x y : S, x ≠ y → ∃ f : Θ, f.val x ≠ f.val y

omit [BorelSpace S] in
private theorem separates (hsep : Separates Θ) : (algebra Θ ν μ).SeparatesPoints := by
  intro x y hxy
  obtain ⟨a,ha⟩ := hsep x y hxy
  let c : Θ := (Real.pi / (a.val x - a.val y)) • a
  have hc : chi c x ≠ chi c y := by
    have he : c.val x = Real.pi + c.val y := by
      change Real.pi / (a.val x - a.val y) * a.val x =
        Real.pi + Real.pi / (a.val x - a.val y) * a.val y
      have hne := sub_ne_zero.mpr ha
      field_simp
      ring
    unfold chi
    rw [he, wave_add, show wave Real.pi = -1 from Complex.exp_pi_mul_I, neg_one_mul]
    intro h
    have hh : (2:ℂ) * wave (c.val y) = 0 := by linear_combination -h
    exact (Complex.exp_ne_zero _) ((mul_eq_zero.mp hh).resolve_left (by norm_num))
  by_cases hre : (chi c x).re = (chi c y).re
  · exact ⟨sinTest c, ⟨sinTest c, sin_mem c, rfl⟩, fun h => hc (Complex.ext hre h)⟩
  · exact ⟨cosTest c, ⟨cosTest c, cos_mem c, rfl⟩, hre⟩

private theorem good_of_mem (h : Converges Θ ν μ) {f : C(S, ℝ)}
    (hf : f ∈ algebra Θ ν μ) : Good Θ ν μ (fun x => (f x:ℂ)) := by
  simpa only [mul_one] using hf _ (good_one h)

private theorem tends_of_mem (h : Converges Θ ν μ) {f : C(S, ℝ)}
    (hf : f ∈ algebra Θ ν μ) :
    Tendsto (fun n => ∫ x, f x ∂(ν n).toMeasure)
      atTop (𝓝 (∫ x, f x ∂μ.toMeasure)) := by
  have hc := ((good_of_mem h hf).2 0).2
  simp only [chi_zero, mul_one, integral_complex_ofReal] at hc
  simpa only [Function.comp_apply, Complex.ofReal_re] using
    Complex.continuous_re.continuousAt.tendsto.comp hc

/-- A second real algebra allows approximation of a clipping function on
the full bounded range of a trigonometric approximant. -/
private def post (A : Subalgebra ℝ C(S, ℝ)) (f : C(S, ℝ)) :
    Subalgebra ℝ C(ℝ, ℝ) where
  carrier := {g | g.comp f ∈ A}
  algebraMap_mem' r := A.algebraMap_mem r
  zero_mem' := A.zero_mem
  one_mem' := A.one_mem
  add_mem' := fun ha hb => A.add_mem ha hb
  mul_mem' := fun ha hb => A.mul_mem ha hb

omit [MeasurableSpace S] [BorelSpace S] in
private theorem post_separates {A : Subalgebra ℝ C(S, ℝ)} {f : C(S, ℝ)}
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
theorem approximate (hsep : Separates Θ) (h : Converges Θ ν μ) (φ : S →ᵇ ℝ) {K : Set S}
    (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : S →ᵇ ℝ, (∀ x, ‖ψ x‖ ≤ ‖φ‖ + δ) ∧
      (∀ x ∈ K, ‖ψ x - φ x‖ ≤ δ) ∧
      Tendsto (fun n => ∫ x, ψ x ∂(ν n).toMeasure)
        atTop (𝓝 (∫ x, ψ x ∂μ.toMeasure)) := by
  obtain ⟨f,hf,hf'⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      (separates (ν := ν) (μ := μ) hsep) φ.toContinuousMap hK (half_pos hδ)
  obtain ⟨B,hB⟩ := (good_of_mem h hf).1
  obtain ⟨g,hg,hg'⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      (post_separates hf) (clip ‖φ‖) (isCompact_Icc (a := -B) (b := B)) (half_pos hδ)
  have hclose (x : S) : ‖g (f x) - clip ‖φ‖ (f x)‖ < δ / 2 := by
    apply hg'
    have hx := hB x
    rw [Complex.norm_real, Real.norm_eq_abs] at hx
    exact abs_le.mp hx
  have hb (x : S) : ‖g.comp f x‖ ≤ ‖φ‖ + δ := by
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

private theorem integral_close (ρ : ProbabilityMeasure S) (φ ψ : S →ᵇ ℝ)
    {K : Set S} (hK : MeasurableSet K) {δ : ℝ} (hδ : 0 < δ)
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
    ← integral_add_compl (f := fun x => ψ x - φ x) hK
      ((ψ.integrable _).sub (φ.integrable _))]
  exact (norm_add_le _ _).trans (by linarith)


/-- Every open neighborhood of a single compact set captures almost all
of the limit law and, eventually, almost all of the approximating laws. -/
def Concentrates (ν : ℕ → ProbabilityMeasure S) (μ : ProbabilityMeasure S) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set S, IsCompact K ∧
    ∀ U : Set S, IsOpen U → K ⊆ U →
      μ.toMeasure Uᶜ ≤ ENNReal.ofReal ε ∧
      ∀ᶠ n in atTop, (ν n).toMeasure Uᶜ ≤ ENNReal.ofReal ε

theorem weak (hsep : Separates Θ) (h : Converges Θ ν μ) (ht : Concentrates ν μ) :
    Tendsto ν atTop (𝓝 μ) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_
  intro φ
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/8
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK,hprob⟩ := ht (δ / (2 * ‖φ‖ + δ)) (by positivity)
  obtain ⟨ψ,hb,hn,hψ⟩ := approximate hsep h φ hK (half_pos hδ)
  let U := {x | ‖ψ x - φ x‖ < δ}
  have ho : IsOpen U := isOpen_lt (ψ.continuous.sub φ.continuous).norm continuous_const
  have hsub : K ⊆ U := fun x hx => (hn x hx).trans_lt (half_lt_self hδ)
  obtain ⟨hm,hv⟩ := hprob U ho hsub
  have hbound : ∀ x, ‖ψ x‖ ≤ ‖φ‖ + δ := fun x => (hb x).trans (by linarith)
  have hnear : ∀ x ∈ U, ‖ψ x - φ x‖ ≤ δ := fun _ hx => le_of_lt hx
  have hμ := integral_close μ φ ψ ho.measurableSet hδ hbound hnear hm
  filter_upwards [Metric.tendsto_nhds.mp hψ δ hδ,hv] with i hi hi'
  have hν := integral_close (ν i) φ ψ ho.measurableSet hδ hbound hnear hi'
  refine (dist_triangle4_right _ _ (∫ f, ψ f ∂(ν i).toMeasure)
    (∫ f, ψ f ∂μ.toMeasure)).trans_lt ?_
  exact (add_lt_add_of_le_of_lt (add_le_add hν hμ) hi).trans (by unfold δ; linarith)

end Window.JointCriterion
