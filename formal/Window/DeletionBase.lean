import Window.Estimates
import Window.PrefixVariance
import Mathlib.Probability.Integration

/-!
One-step variance inequality for a row revealing one categorical value.
The incoming state and bin coefficients may be arbitrary bounded functions
of the preceding rows. We derive the exact orthogonality needed for a
centered deletion estimate directly from finite-family independence.
-/

noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Window.Deletion
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {M : ℕ → Ω → ℕ} {t : ℝ} {k : ℕ} {F G : Ω → ℝ}

def vec (M : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) (i : Finset.range k) := M i.val ω

/-- A bounded function determined by the first k rows. -/
structure Past (M : ℕ → Ω → ℕ) (k : ℕ) (F : Ω → ℝ) : Prop where
  same : ∀ ω η, (∀ i < k, M i ω = M i η) → F ω = F η
  bdd : ∃ C : ℝ, ∀ ω, ‖F ω‖ ≤ C

omit [MeasurableSpace Ω] in
theorem Past.factor (h : Past M k F) :
    ∃ f : (Finset.range k → ℕ) → ℝ, F = f ∘ vec M k := by
  let f := Function.extend (vec M k) F (fun _ => 0)
  refine ⟨f, ?_⟩
  funext ω
  have hh : ∃ η, vec M k η = vec M k ω := ⟨ω,rfl⟩
  simp only [f, Function.comp_apply, Function.extend, dif_pos hh]
  apply h.same
  intro i hi
  exact (congrFun hh.choose_spec ⟨i, Finset.mem_range.mpr hi⟩).symm

omit [MeasurableSpace Ω] in
theorem Past.mono (h : Past M k F) {j : ℕ} (hle : k ≤ j) : Past M j F :=
  ⟨fun ω η hw => h.same ω η fun i hi => hw i (hi.trans_le hle), h.bdd⟩

omit [MeasurableSpace Ω] in
theorem Past.const (c : ℝ) : Past M k (fun _ => c) :=
  ⟨fun _ _ _ => rfl, ⟨‖c‖,fun _ => le_rfl⟩⟩

omit [MeasurableSpace Ω] in
theorem Past.add (hf : Past M k F) (hg : Past M k G) : Past M k (fun ω => F ω + G ω) := by
  obtain ⟨a,ha⟩ := hf.bdd
  obtain ⟨b,hb⟩ := hg.bdd
  exact ⟨fun ω η hw => congrArg₂ (·+·) (hf.same ω η hw) (hg.same ω η hw),
    ⟨a+b, fun ω => (norm_add_le _ _).trans (add_le_add (ha ω) (hb ω))⟩⟩

omit [MeasurableSpace Ω] in
theorem Past.sub (hf : Past M k F) (hg : Past M k G) : Past M k (fun ω => F ω - G ω) := by
  obtain ⟨a,ha⟩ := hf.bdd
  obtain ⟨b,hb⟩ := hg.bdd
  exact ⟨fun ω η hw => congrArg₂ (·-·) (hf.same ω η hw) (hg.same ω η hw),
    ⟨a+b, fun ω => (norm_sub_le _ _).trans (add_le_add (ha ω) (hb ω))⟩⟩

omit [MeasurableSpace Ω] in
theorem Past.mul (hf : Past M k F) (hg : Past M k G) : Past M k (fun ω => F ω * G ω) := by
  obtain ⟨a,ha⟩ := hf.bdd
  obtain ⟨b,hb⟩ := hg.bdd
  refine ⟨fun ω η hw => congrArg₂ (·*·) (hf.same ω η hw) (hg.same ω η hw), ⟨a*b,fun ω => ?_⟩⟩
  rw [norm_mul]
  exact mul_le_mul (ha ω) (hb ω) (norm_nonneg _) ((norm_nonneg _).trans (ha ω))

omit [MeasurableSpace Ω] in
theorem Past.sq (hf : Past M k F) : Past M k (fun ω => F ω ^ 2) := by
  simpa only [pow_two] using hf.mul hf

omit [MeasurableSpace Ω] in
theorem Past.sum {A : ℕ → Ω → ℝ} {s : Finset ℕ}
    (h : ∀ i ∈ s, Past M k (A i)) : Past M k (fun ω => ∑ i ∈ s, A i ω) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Past.const (M := M) (k := k) 0)
  | @insert i s hn ih =>
    simp only [Finset.sum_insert hn]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

def hit (M : ℕ → Ω → ℕ) (k m : ℕ) (ω : Ω) : ℝ := if M k ω = m then 1 else 0

omit [MeasurableSpace Ω] in
theorem past_hit (M : ℕ → Ω → ℕ) {j k : ℕ} (hj : j < k) (m : ℕ) : Past M k (hit M j m) := by
  refine ⟨fun ω η hw => ?_, ⟨1, fun ω => ?_⟩⟩
  · unfold hit
    rw [hw j hj]
  · unfold hit
    split <;> simp

open Window.Localization
variable (h : GeometricRows μ M t)

omit [IsProbabilityMeasure μ] in
theorem Past.meas (hf : Past M k F) (h : GeometricRows μ M t) : Measurable F := by
  obtain ⟨f,rfl⟩ := hf.factor
  exact (measurable_of_countable f).comp (measurable_pi_lambda _ fun i => h.meas i.val)

theorem Past.int (hf : Past M k F) (h : GeometricRows μ M t) : Integrable F μ := by
  obtain ⟨a,ha⟩ := hf.bdd
  exact (integrable_const a).mono' (hf.meas h).aestronglyMeasurable (Eventually.of_forall ha)

omit [IsProbabilityMeasure μ] in
include h in
theorem hit_mean (k m : ℕ) : (∫ ω, hit M k m ω ∂μ) = mass t k m := by
  have he : hit M k m = {ω | M k ω = m}.indicator (fun _ => (1:ℝ)) := by
    funext ω
    simp only [hit, Set.indicator_apply, mem_setOf_eq]
  have hm : MeasurableSet {ω | M k ω = m} := h.meas k (measurableSet_singleton m)
  rw [he, integral_indicator_const _ hm, h.prob, smul_eq_mul,
    mul_one]

omit [IsProbabilityMeasure μ] in
include h in
theorem past_times_hit (hf : Past M k F) (m : ℕ) :
    (∫ ω, F ω * hit M k m ω ∂μ) = (∫ ω, F ω ∂μ) * mass t k m := by
  have ha : IndepFun F (hit M k m) μ := by
    obtain ⟨f,rfl⟩ := hf.factor
    let g (x : ({k} : Finset ℕ) → ℕ) : ℝ := if x ⟨k,by simp⟩ = m then 1 else 0
    have hd : Disjoint (Finset.range k) ({k} : Finset ℕ) := by simp
    exact (h.indep.indepFun_finset _ _ hd h.meas).comp (measurable_of_countable f)
      (measurable_of_countable g)
  rw [ha.integral_mul' (hf.meas h).aestronglyMeasurable
    ((past_hit M (Nat.lt_succ_self k) m).meas h).aestronglyMeasurable, hit_mean h]

include h in
/-- Every predictable multiple of the centered categorical hit has mean zero. -/
theorem centered_orthogonal (hf : Past M k F) (m : ℕ) :
    (∫ ω, F ω * (hit M k m ω - mass t k m) ∂μ) = 0 := by
  simp only [mul_sub]
  rw [integral_sub (((hf.mono (Nat.le_succ k)).mul
    (past_hit M (Nat.lt_succ_self k) m)).int h) ((hf.int h).mul_const _),
    past_times_hit h hf, integral_mul_const, sub_self]

def jump (M : ℕ → Ω → ℕ) (t : ℝ) (k : ℕ) (s : Finset ℕ) (A : ℕ → Ω → ℝ) (ω : Ω) :=
  ∑ m ∈ s, A m ω * (hit M k m ω - mass t k m)

variable {s : Finset ℕ} {A : ℕ → Ω → ℝ}

omit [MeasurableSpace Ω] in
theorem jump_past (t : ℝ) (ha : ∀ m ∈ s, Past M k (A m)) : Past M (k+1) (jump M t k s A) :=
  Past.sum (A := fun m ω => A m ω * (hit M k m ω - mass t k m))
    (fun m hm => ((ha m hm).mono (Nat.le_succ k)).mul
      ((past_hit M (Nat.lt_succ_self k) m).sub (Past.const _)))

include h in
theorem jump_orthogonal (hf : Past M k F) (ha : ∀ m ∈ s, Past M k (A m)) :
    (∫ ω, F ω * jump M t k s A ω ∂μ) = 0 := by
  have hh (m) (hm : m ∈ s) :
      Integrable (fun ω => F ω * A m ω * (hit M k m ω - mass t k m)) μ :=
    ((((hf.mul (ha m hm)).mono (Nat.le_succ k)).mul
      ((past_hit M (Nat.lt_succ_self k) m).sub (Past.const _)))).int h
  simp only [jump, Finset.mul_sum, ← mul_assoc]
  rw [integral_finset_sum s hh]
  exact Finset.sum_eq_zero (fun m hm => centered_orthogonal h (hf.mul (ha m hm)) m)

include h in
theorem jump_square (ha : ∀ m ∈ s, Past M k (A m)) :
    (∫ ω, jump M t k s A ω ^ 2 ∂μ) ≤
      ∑ m ∈ s, (∫ ω, A m ω ^ 2 ∂μ) * mass t k m := by
  let U ω := ∑ m ∈ s, A m ω * hit M k m ω
  let Z ω := ∑ m ∈ s, A m ω * mass t k m
  have hz : Past M k Z := Past.sum (A := fun m ω => A m ω * mass t k m)
    (fun m hm => (ha m hm).mul (Past.const _))
  have hJ := jump_past t ha
  have he (ω : Ω) : jump M t k s A ω = U ω - Z ω := by
    simp only [jump, U, Z, mul_sub, Finset.sum_sub_distrib]
  have hsq (ω : Ω) : U ω^2 = ∑ m ∈ s, A m ω^2 * hit M k m ω := by
    simp only [U, hit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    split <;> simp
  have hsqmean : (∫ ω, U ω ^ 2 ∂μ) =
      ∑ m ∈ s, (∫ ω, A m ω ^ 2 ∂μ) * mass t k m := by
    simp_rw [hsq]
    rw [integral_finset_sum s (fun m hm =>
      ((((ha m hm).sq.mono (Nat.le_succ k)).mul (past_hit M (Nat.lt_succ_self k) m))).int h)]
    exact Finset.sum_congr rfl fun m hm => past_times_hit h (ha m hm).sq m
  rw [← hsqmean]
  have horth := jump_orthogonal h ((Past.const 2).mul hz) ha
  have heq (ω : Ω) : U ω^2 =
      (jump M t k s A ω^2 + 2 * Z ω * jump M t k s A ω) + Z ω^2 := by
    rw [he]
    ring
  have hi : Integrable (fun ω => 2 * Z ω * jump M t k s A ω) μ :=
    ((((Past.const 2).mul hz).mono (Nat.le_succ k)).mul hJ).int h
  have hi' := hJ.sq.int h
  have hi'' : Integrable (fun ω => jump M t k s A ω^2 + 2 * Z ω * jump M t k s A ω) μ :=
    hi'.add hi
  simp_rw [heq]
  rw [integral_add hi'' (hz.sq.int h), integral_add hi' hi, horth, add_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

def mart (M : ℕ → Ω → ℕ) (t : ℝ) (s : Finset ℕ) (B : ℕ → ℕ → Ω → ℝ)
    (k : ℕ) (ω : Ω) := ∑ j ∈ Finset.range k, jump M t j s (B j) ω

variable {B : ℕ → ℕ → Ω → ℝ}

omit [MeasurableSpace Ω] in
theorem mart_past (t : ℝ) (hB : ∀ j, ∀ m ∈ s, Past M j (B j m)) (k : ℕ) :
    Past M k (mart M t s B k) :=
  Past.sum (A := fun j => jump M t j s (B j))
    (fun j hj => (jump_past t (hB j)).mono (Finset.mem_range.mp hj))

include h in
theorem mart_mean (hB : ∀ j, ∀ m ∈ s, Past M j (B j m)) (k : ℕ) :
    (∫ ω, mart M t s B k ω ∂μ) = 0 := by
  unfold mart
  rw [integral_finset_sum _ (fun i _ => (jump_past t (hB i)).int h)]
  apply Finset.sum_eq_zero
  intro j _
  simpa only [one_mul] using jump_orthogonal h (Past.const 1) (hB j)

include h in
/-- A direct finite martingale isometry bound with predictable coefficients. -/
theorem mart_square (hB : ∀ j, ∀ m ∈ s, Past M j (B j m)) (k : ℕ) :
    (∫ ω, mart M t s B k ω ^ 2 ∂μ) ≤
      ∑ j ∈ Finset.range k, ∑ m ∈ s, (∫ ω, B j m ω ^ 2 ∂μ) * mass t j m := by
  induction k with
  | zero => simp [mart]
  | succ k ih =>
    let X := mart M t s B k
    let Y := jump M t k s (B k)
    have hx : Past M k X := mart_past t hB k
    have hy : Past M (k+1) Y := jump_past t (hB k)
    have he (ω) : mart M t s B (k+1) ω ^ 2 =
        (X ω ^ 2 + 2 * X ω * Y ω) + Y ω ^ 2 := by
      simp only [X,Y,mart,Finset.sum_range_succ]
      ring
    have hi : Integrable (fun ω => 2 * X ω * Y ω) μ :=
      ((((Past.const 2).mul hx).mono (Nat.le_succ k)).mul hy).int h
    have hi' : Integrable (fun ω => X ω ^ 2 + 2 * X ω * Y ω) μ := (hx.sq.int h).add hi
    have ho : (∫ ω, 2 * X ω * Y ω ∂μ) = 0 :=
      jump_orthogonal h ((Past.const 2).mul hx) (hB k)
    simp_rw [he]
    rw [integral_add hi' (hy.sq.int h), integral_add (hx.sq.int h) hi, ho,
      add_zero, Finset.sum_range_succ]
    exact add_le_add ih (jump_square h (hB k))

end Window.Deletion
