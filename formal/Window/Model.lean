import Mathlib.Combinatorics.Enumerative.Partition
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
The sample space is mathlib's type of all partitions of n. It includes each
unordered partition exactly once. All expectations here are uniform on that
finite type. Indices of ranked sequences start at zero.
-/

noncomputable section
open scoped BigOperators ENNReal
open Real
namespace Window.Model

variable {n : ℕ}

def occupied (q : Nat.Partition n) : Finset ℕ :=
  q.parts.toFinset.image (fun j => q.parts.count j)

theorem mem_occupied (q : Nat.Partition n) (m : ℕ) :
    m ∈ occupied q ↔ 0 < m ∧ ∃ j, q.parts.count j = m := by
  simp only [occupied, Finset.mem_image, Multiset.mem_toFinset]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨Multiset.count_pos.mpr hj, j, rfl⟩
  · rintro ⟨hm,j,rfl⟩
    exact ⟨j, Multiset.count_pos.mp hm, rfl⟩

theorem occupied_pos {q : Nat.Partition n} {m : ℕ} (hm : m ∈ occupied q) : 0 < m :=
  ((mem_occupied q m).mp hm).1

theorem parts_bound (q : Nat.Partition n) : q.parts.card ≤ n := by
  have aux : ∀ s : Multiset ℕ, (∀ j ∈ s, 0 < j) → s.card ≤ s.sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      intro h
      have ha := h a (by simp)
      have hs := ih fun j hj => h j (by simp [hj])
      rw [Multiset.card_cons, Multiset.sum_cons]
      omega
  simpa [q.parts_sum] using aux q.parts (fun _ h => q.parts_pos h)

theorem occupied_bound {q : Nat.Partition n} {m : ℕ} (hm : m ∈ occupied q) : m ≤ n := by
  obtain ⟨_,j,rfl⟩ := (mem_occupied q m).mp hm
  exact (Multiset.count_le_card _ _).trans (parts_bound q)

/-- The example in the manuscript, with multiplicities 2, 2, 1. -/
def example15 : Nat.Partition 15 :=
  ⟨{4,4,3,3,1}, by simp, by decide⟩

theorem example15_occupied : occupied example15 = {1,2} := by
  decide

def D (q : Nat.Partition n) (a : ℂ) : ℂ :=
  ∑ m ∈ occupied q, (m : ℂ) ^ a

theorem example15_power (a : ℂ) : D example15 a = 1 + (2 : ℂ) ^ a := by
  simp [D, example15_occupied]

def t (n : ℕ) : ℝ := Real.pi / Real.sqrt (6 * (n : ℝ))
def H (n : ℕ) : ℝ := Real.log (1 / t n)
def eps (n : ℕ) : ℝ := Real.sqrt (t n)

theorem t_pos (hn : 0 < n) : 0 < t n := by
  unfold t
  positivity

theorem t_lt_one (hn : 2 ≤ n) : t n < 1 := by
  have h : (12:ℝ) ≤ 6 * n := by
    have e : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have s := Real.sq_sqrt (show (0:ℝ) ≤ 6 * n by linarith)
  have d := Real.sqrt_nonneg (6 * (n:ℝ))
  have d' : (3.15:ℝ) < √(6 * (n:ℝ)) := by nlinarith
  exact (div_lt_one (by linarith : (0:ℝ) < √(6 * (n:ℝ)))).mpr
    (lt_trans Real.pi_lt_d2 d')

theorem H_pos (hn : 2 ≤ n) : 0 < H n :=
  Real.log_pos ((one_lt_div (t_pos (by omega : 0 < n))).mpr (t_lt_one hn))

def exponent (n : ℕ) (z : ℂ) : ℂ := 1/2 + z / (H n : ℂ)
def meanD (n : ℕ) (z : ℂ) : ℂ :=
  (∑ q : Nat.Partition n, D q (exponent n z)) / Fintype.card (Nat.Partition n)
def X (q : Nat.Partition n) (z : ℂ) : ℂ :=
  (Real.sqrt (t n / H n) : ℂ) * (D q (exponent n z) - meanD n z)

theorem differentiable_power (q : Nat.Partition n) :
    Differentiable ℂ (fun z => D q (exponent n z)) := by
  unfold D
  refine Differentiable.sum fun m hm => ?_
  have h : (m:ℂ) ≠ 0 := by exact_mod_cast (occupied_pos hm).ne'
  simp_rw [Complex.cpow_def_of_ne_zero h]
  unfold exponent
  exact Complex.differentiable_exp.comp
    (((differentiable_const _).add (differentiable_id.div_const _)).const_mul _)

theorem entire_X (q : Nat.Partition n) : Differentiable ℂ (X q) := by
  unfold X meanD
  exact ((differentiable_power q).sub
    ((Differentiable.sum fun p _ => differentiable_power p).div_const _)).const_mul _

def analyticX (q : Nat.Partition n) :
    {f : C(ℂ, ℂ) // Differentiable ℂ f} :=
  ⟨⟨X q, (entire_X q).continuous⟩, entire_X q⟩

theorem sum_X_zero (n : ℕ) (z : ℂ) : ∑ q : Nat.Partition n, X q z = 0 := by
  have hn : (Fintype.card (Nat.Partition n) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Nat.Partition n)).ne'
  simp only [X, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, meanD]
  rw [mul_div_cancel₀ _ hn, sub_self, mul_zero]

def ranked (q : Nat.Partition n) (i : ℕ) : ℝ :=
  t n * (((occupied q).sort (· ≥ ·))[i]?.getD 0 : ℕ)

theorem ranked_zero {q : Nat.Partition n} {i : ℕ} (hi : (occupied q).card ≤ i) :
    ranked q i = 0 := by
  simp [ranked, List.getElem?_eq_none (show ((occupied q).sort (· ≥ ·)).length ≤ i by simpa using hi)]


theorem ranked_mem (q : Nat.Partition n) (p : ℝ≥0∞) : Memℓp (ranked q) p := by
  refine Memℓp.of_exponent_ge (memℓp_zero ?_) (bot_le : (0:ℝ≥0∞) ≤ p)
  refine (Finset.range (occupied q).card).finite_toSet.subset ?_
  intro i hi
  exact Finset.mem_range.mpr (lt_of_not_ge (fun e => hi (ranked_zero e)))

def Y (p : ℝ≥0∞) (q : Nat.Partition n) : lp (fun _ : ℕ => ℝ) p :=
  ⟨ranked q, ranked_mem q p⟩

def score (f : ℝ → ℝ) (q : Nat.Partition n) :=
  ∑ m ∈ occupied q, f (eps n * m)

def U (f : ℝ → ℝ) (q : Nat.Partition n) :=
  Real.sqrt (eps n) * (score f q -
    (∑ a : Nat.Partition n, score f a) / Fintype.card (Nat.Partition n))

theorem sum_U_zero (n : ℕ) (f : ℝ → ℝ) : ∑ q : Nat.Partition n, U f q = 0 := by
  have hn : (Fintype.card (Nat.Partition n) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Nat.Partition n)).ne'
  simp only [U, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hn, sub_self, mul_zero]

theorem real_on_axis (q : Nat.Partition n) (x : ℝ) : (X q x).im = 0 := by
  have h (a : Nat.Partition n) : D a (exponent n ↑x) =
      ((∑ m ∈ occupied a, (m:ℝ)^((1:ℝ)/2 + x / H n) : ℝ) : ℂ) := by
    rw [D, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [Complex.ofReal_cpow (Nat.cast_nonneg m)]
    simp [exponent]
  unfold X meanD
  simp_rw [h]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_im]

end Window.Model
