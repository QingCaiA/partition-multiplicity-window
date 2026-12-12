import Window.Conditioning
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.GCongr

/-!
# Geometric intensities and localization of all occupied values

The zero-based row j corresponds to paper index j+1. We derive both intensity
bounds in Section 2, then give a quantitative localization estimate at the
Section 1 cutoff. The final theorem instantiates it with the floor coupling.
-/

open MeasureTheory ProbabilityTheory Real Filter Set Window.Extremes
open scoped Topology BigOperators ENNReal
noncomputable section
namespace Window.Localization
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {M : ℕ → Ω → ℕ} {t : ℝ}

/-- Paper row j+1 at positive or zero multiplicity m. -/
def mass (t : ℝ) (j m : ℕ) : ℝ :=
  (1 - q t j) * Real.exp (-t * (((j + 1) * m : ℕ) : ℝ))

theorem mass_nonneg (ht : 0 < t) (j m : ℕ) : 0 ≤ mass t j m :=
  mul_nonneg (sub_nonneg.mpr (q_lt_one ht j).le) (Real.exp_pos _).le

theorem mass_diff (t : ℝ) (j m : ℕ) :
    mass t j m = q (t * m) j - q (t * (m + 1 : ℝ)) j := by
  unfold mass q
  rw [sub_mul, one_mul, ← Real.exp_add]
  push_cast
  congr 2 <;> ring

theorem hasSum_q (ht : 0 < t) : HasSum (q t) (1 / (Real.exp t - 1)) := by
  have hg := (hasSum_geometric_of_lt_one (Real.exp_pos (-t)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))).mul_right (Real.exp (-t))
  have hden : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have he : (1 - Real.exp (-t))⁻¹ * Real.exp (-t) = 1 / (Real.exp t - 1) := by
    rw [Real.exp_neg]
    have hp := Real.exp_pos t
    field_simp
    ring
  rw [he] at hg
  convert hg using 1
  funext j
  symm
  change Real.exp (-t) ^ j * Real.exp (-t) = q t j
  rw [← Real.exp_nat_mul, ← Real.exp_add, q]
  congr 1
  ring

/-- The exact infinite row intensity of a positive multiplicity. -/
theorem intensity (ht : 0 < t) {m : ℕ} (hm : 0 < m) :
    HasSum (fun j => mass t j m)
      (1 / (Real.exp (t * m) - 1) - 1 / (Real.exp (t * (m + 1 : ℝ)) - 1)) := by
  simp_rw [mass_diff]
  exact (hasSum_q (show 0 < t * m by positivity)).sub
    (hasSum_q (show 0 < t * ((m : ℝ) + 1) by positivity))

/-- The derivative estimate behind the collision bound. -/
theorem exp_over_sq {x : ℝ} (hx : 0 < x) :
    Real.exp x / (Real.exp x - 1) ^ 2 ≤ 1 / x ^ 2 := by
  have h : x ≤ 2 * Real.sinh (x / 2) := by
    linarith [Real.self_le_sinh_iff.mpr (show 0 ≤ x / 2 by linarith)]
  have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (x / 2)).le
  have haux : Real.exp (x / 2) * x ≤ Real.exp x - 1 := by
    rw [Real.sinh_eq] at hmul
    have he : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
      rw [← Real.exp_add, add_halves]
    have hneg : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith only [hmul, he, hneg]
  have h2 := pow_le_pow_left₀ (by positivity) haux 2
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves] at h2
  have hd := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact h2

private theorem increasing_error :
    MonotoneOn (fun x : ℝ => 1 / (Real.exp x - 1) - 1 / x) (Ioi 0) := by
  let d := fun x : ℝ => 1 / x ^ 2 - Real.exp x / (Real.exp x - 1) ^ 2
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt
      (fun y => 1 / (Real.exp y - 1) - 1 / y) (d x) x := by
    intro x hx
    have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
    convert ((hasDerivAt_const x (1 : ℝ)).div
      ((Real.hasDerivAt_exp x).sub_const 1) he.ne').sub
      ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id' x) (ne_of_gt hx)) using 1
    unfold d
    ring
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun _ hx => sub_nonneg.mpr (exp_over_sq (interior_subset hx)))

theorem intensity_le (ht : 0 < t) {m : ℕ} (hm : 0 < m) :
    (∑' j, mass t j m) ≤ 1 / (t * m * (m + 1 : ℝ)) := by
  rw [(intensity ht hm).tsum_eq]
  have h := increasing_error (show t * m ∈ Ioi (0 : ℝ) from mul_pos ht (by positivity))
    (show t * (m + 1 : ℝ) ∈ Ioi (0 : ℝ) from mul_pos ht (by positivity)) (by nlinarith)
  have he : 1 / (t * m) - 1 / (t * (m + 1 : ℝ)) =
      1 / (t * m * (m + 1 : ℝ)) := by field_simp; ring
  rw [← he]
  dsimp at h
  linarith

theorem mass_le (ht : 0 < t) (j m : ℕ) :
    mass t j m ≤ t * (j + 1 : ℝ) := by
  have h1 : 1 - q t j ≤ t * (j + 1 : ℝ) := by
    unfold q
    linarith [Real.add_one_le_exp (-((j : ℝ) + 1) * t)]
  refine (mul_le_of_le_one_right (sub_nonneg.mpr (q_lt_one ht j).le)
    (Real.exp_le_one_iff.mpr ?_)).trans h1
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (Nat.cast_nonneg _)

theorem prefix_intensity_le (ht : 0 < t) (K m : ℕ) :
    (∑ j ∈ Finset.range K, mass t j m) ≤ t * (K : ℝ) ^ 2 := by
  have he := Finset.sum_le_card_nsmul (Finset.range K) (fun j => mass t j m)
    (t * K) (fun j hj => (mass_le ht j m).trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hj))) ht.le))
  rw [Finset.card_range, nsmul_eq_mul] at he
  exact he.trans_eq (by ring)

theorem mass_lower (ht : 0 < t) {j m : ℕ}
    (hsmall : t * (j + 1 : ℝ) * (m + 1 : ℝ) ≤ 2) :
    Real.exp (-2) * t * (j + 1 : ℝ) ≤ mass t j m := by
  let u := t * (j + 1 : ℝ)
  have hu : 0 < u := by unfold u; positivity
  have h1 : u * Real.exp (-u) ≤ 1 - Real.exp (-u) := by
    have he : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) (Real.exp_pos (-u)).le]
  have heq : mass t j m = (1 - Real.exp (-u)) * Real.exp (-u * m) := by
    unfold mass q u
    push_cast
    ring_nf
  rw [heq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
  rw [mul_assoc u, ← Real.exp_add]
  have he : -2 ≤ -u + -u * m := by unfold u; linarith
  exact (show Real.exp (-2) * t * (j + 1 : ℝ) = u * Real.exp (-2) by unfold u; ring).le.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hu.le)

private theorem sum_shift (n : ℕ) :
    (∑ j ∈ Finset.range n, (j + 1 : ℝ)) = (n : ℝ) * (n + 1 : ℝ) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

theorem prefix_intensity_ge (ht : 0 < t) {J L m : ℕ} (hle : L ≤ J)
    (hsmall : t * L * (m + 1 : ℝ) ≤ 2) :
    Real.exp (-2) * t * (L : ℝ) ^ 2 / 2 ≤ ∑ j ∈ Finset.range J, mass t j m := by
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hle) (fun j _ _ => mass_nonneg ht j m))
  calc
    _ ≤ ∑ j ∈ Finset.range L, Real.exp (-2) * t * (j + 1 : ℝ) := by
      rw [← Finset.mul_sum, sum_shift]
      nlinarith [show 0 ≤ Real.exp (-2) * t * L by positivity]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      apply mass_lower ht
      have hj' : (j : ℝ) + 1 ≤ L := by
        exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj' ht.le)
        (by positivity)).trans hsmall

/-- A countable union bound using a summable real-valued majorant. -/
private theorem prob_union_le {S : ℕ → Set Ω} {f : ℕ → ℝ} {c : ℝ}
    (h : ∀ j, μ.real (S j) ≤ f j) (hs : HasSum f c) :
    μ.real (⋃ j, S j) ≤ c := by
  have hn : ∀ j, 0 ≤ f j := fun j => measureReal_nonneg.trans (h j)
  have he : (∑' j, ENNReal.ofReal (f j)) = ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hn hs.summable, hs.tsum_eq]
  have hm : μ (⋃ j, S j) ≤ ENNReal.ofReal c := by
    refine (measure_iUnion_le S).trans ?_
    rw [← he]
    apply ENNReal.tsum_le_tsum
    intro j
    rw [← ofReal_measureReal (μ := μ) (s := S j)]
    exact ENNReal.ofReal_le_ofReal (h j)
  have hc : 0 ≤ c := by rw [← hs.tsum_eq]; exact tsum_nonneg hn
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq (ENNReal.toReal_ofReal hc)

/-- Geometric rows with the indexing of `Window.Extremes`. -/
structure GeometricRows (μ : Measure Ω) (M : ℕ → Ω → ℕ) (t : ℝ) : Prop where
  pos : 0 < t
  meas : ∀ j, Measurable (M j)
  indep : iIndepFun M μ
  prob : ∀ j m, μ.real {ω | M j ω = m} = mass t j m

def missing (M : ℕ → Ω → ℕ) (J m : ℕ) : Set Ω := ⋂ j ∈ Finset.range J, {ω | M j ω = m}ᶜ

def values (M : ℕ → Ω → ℕ) (ω : Ω) : Set ℕ :=
  {m | 0 < m ∧ ∃ j, M j ω = m}

def firstValues (M : ℕ → Ω → ℕ) (J : ℕ) (ω : Ω) : Set ℕ :=
  {m | 0 < m ∧ ∃ j < J, M j ω = m}

variable (h : GeometricRows μ M t)
include h

theorem missing_bound (J m : ℕ) :
    μ.real (missing M J m) ≤ Real.exp (-(∑ j ∈ Finset.range J, mass t j m)) := by
  have hind := h.indep.meas_biInter (S := Finset.range J)
    (s := fun j => {ω | M j ω = m}ᶜ)
    (fun j _ => MeasurableSet.compl ⟨{m}, measurableSet_singleton m, rfl⟩)
  unfold missing
  rw [measureReal_def, hind, ENNReal.toReal_prod, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod (fun _ _ => ENNReal.toReal_nonneg) fun j _ => ?_
  change μ.real ({ω | M j ω = m}ᶜ) ≤ _
  have hm : MeasurableSet {ω | M j ω = m} := (h.meas j) (measurableSet_singleton m)
  rw [measureReal_compl hm, measureReal_univ_eq_one, h.prob]
  linarith [Real.add_one_le_exp (-mass t j m)]

theorem row_tail_le (j b : ℕ) :
    μ.real {ω | b < M j ω} ≤ Real.exp (-t * (j + 1 : ℝ) * (b + 1 : ℝ)) := by
  let a := Real.exp (-t * (j + 1 : ℝ) * (b + 1 : ℝ))
  have he : {ω | b < M j ω} ⊆ ⋃ k : ℕ, {ω | M j ω = k + (b + 1)} := by
    intro ω hω
    change b < M j ω at hω
    exact mem_iUnion.mpr ⟨M j ω - (b + 1), by simp; omega⟩
  refine (measureReal_mono he).trans (prob_union_le (f := fun k =>
    ((1 - q t j) * a) * q t j ^ k) ?_ ?_)
  · intro k
    rw [h.prob, mass]
    dsimp only [a, q]
    rw [← Real.exp_nat_mul]
    push_cast
    rw [mul_assoc (1 - _), ← Real.exp_add]
    apply le_of_eq
    ring_nf
  · have hg := (hasSum_geometric_of_lt_one (q_pos t j).le (q_lt_one h.pos j)).mul_left
      ((1 - q t j) * a)
    have hd := (sub_pos.mpr (q_lt_one h.pos j)).ne'
    convert hg using 1
    change a = _
    field_simp

theorem beyond_prefix_bound (J b : ℕ) :
    μ.real {ω | ∃ j, J ≤ j ∧ b < M j ω} ≤
      Real.exp (-t * (J + 1 : ℝ) * (b + 1 : ℝ)) /
        (1 - Real.exp (-(t * (b + 1 : ℝ)))) := by
  let r := Real.exp (-(t * (b + 1 : ℝ)))
  let a := Real.exp (-t * (J + 1 : ℝ) * (b + 1 : ℝ))
  have ht := h.pos
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have he : {ω | ∃ j, J ≤ j ∧ b < M j ω} ⊆ ⋃ k : ℕ, {ω | b < M (k + J) ω} := by
    rintro ω ⟨j, hj, hω⟩
    exact mem_iUnion.mpr ⟨j - J, by simpa only [mem_setOf_eq, Nat.sub_add_cancel hj] using hω⟩
  refine (measureReal_mono he).trans (prob_union_le (f := fun k => a * r ^ k) ?_ ?_)
  · intro k
    apply (row_tail_le h (k+J) b).trans_eq
    dsimp only [a, r]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    push_cast
    congr 1
    ring
  · rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left a

/-- Two-term bound at arbitrary integer cutoffs. Failure requires a missing
small value or a late row that exceeds the small-value threshold. -/
theorem localization_bound {J L b : ℕ} (hle : L ≤ J)
    (hsmall : t * L * (b + 1 : ℝ) ≤ 2) :
    μ.real {ω | values M ω ≠ firstValues M J ω} ≤
      b * Real.exp (-(Real.exp (-2) * t * (L : ℝ)^2 / 2)) +
      Real.exp (-t * (J + 1 : ℝ) * (b + 1 : ℝ)) /
        (1 - Real.exp (-(t * (b + 1 : ℝ)))) := by
  let A := ⋃ k ∈ Finset.range b, missing M J (k+1)
  let B := {ω | ∃ j, J ≤ j ∧ b < M j ω}
  have bad : {ω | values M ω ≠ firstValues M J ω} ⊆ A ∪ B := by
    intro ω hω
    by_contra hn
    refine hω (Set.Subset.antisymm ?_ ?_)
    · rintro m ⟨hm, j, hj⟩
      refine ⟨hm, ?_⟩
      by_cases hjJ : j < J
      · exact ⟨j, hjJ, hj⟩
      have hmb : m ≤ b := by
        by_contra hg
        exact hn (Or.inr ⟨j, le_of_not_gt hjJ, by rw [hj]; exact lt_of_not_ge hg⟩)
      by_contra hall
      apply hn
      left
      refine mem_iUnion.mpr ⟨m-1, mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
      rw [Nat.sub_add_cancel hm]
      exact mem_iInter.mpr fun i => mem_iInter.mpr fun hi hmi =>
        hall ⟨i, Finset.mem_range.mp hi, hmi⟩
    · rintro m ⟨hm, j, _, hj⟩
      exact ⟨hm, j, hj⟩
  refine (measureReal_mono bad).trans ((measureReal_union_le A B).trans
    (add_le_add ?_ (beyond_prefix_bound h J b)))
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _
    (Real.exp (-(Real.exp (-2) * t * (L : ℝ)^2 / 2))) ?_).trans_eq (by simp)
  intro k hk
  apply (missing_bound h J (k+1)).trans
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply prefix_intensity_ge h.pos hle
  have hk' : ((k + 1 : ℕ) : ℝ) ≤ b := by
    exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
  exact (mul_le_mul_of_nonneg_left (show ((k + 1 : ℕ) : ℝ) + 1 ≤ b + 1 by linarith)
    (mul_nonneg h.pos.le (Nat.cast_nonneg L))).trans hsmall

/-- Cutoff in Section 1. -/
def cutoff (t : ℝ) := ⌈(Real.log (1 / t)) ^ 3 / Real.sqrt t⌉₊

omit h in
private theorem sqrt_mul_log_le (ht : 0 < t) (H : ℝ) (hH : 0 ≤ H)
    (he : Real.exp H = 1 / t) : Real.sqrt t * H ≤ 1 := by
  have h1 : H ≤ Real.exp (H / 2) := by
    have ha := Real.add_one_le_exp (H / 4)
    have hb := pow_le_pow_left₀ (show 0 ≤ H/4 + 1 by linarith) ha 2
    rw [sq (Real.exp _), ← Real.exp_add, show H/4 + H/4 = H/2 by ring] at hb
    nlinarith [sq_nonneg (H/4 - 1)]
  have h2 : Real.sqrt t * Real.exp (H/2) = 1 := by
    have hh : (Real.sqrt t * Real.exp (H/2)) ^ 2 = 1 := by
      rw [mul_pow, Real.sq_sqrt ht.le, sq, ← Real.exp_add, add_halves, he]
      field_simp
    nlinarith [show 0 ≤ Real.sqrt t * Real.exp (H/2) by positivity]
  exact (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans_eq h2

omit h in
private theorem tail_denominator (ht : 0 < t) (ht1 : t ≤ 1) (b : ℕ) :
    t / 2 ≤ 1 - Real.exp (-(t * (b + 1 : ℝ))) := by
  have he : Real.exp (-(t * (b + 1 : ℝ))) ≤ Real.exp (-t) := by
    apply Real.exp_le_exp.mpr
    nlinarith [show 0 ≤ t * b by positivity]
  have ha : Real.exp (-t) ≤ 1 / (t + 1) := by
    rw [Real.exp_neg, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (Real.add_one_le_exp t)
  have hf : 1 / (t + 1) ≤ 1 - t / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- An explicit superpolynomial estimate. For H = log(1/t) ≥ 2 the probability
is at most 3 exp(-exp(-2) H²/8)/t. -/
theorem localization_explicit (hH : 2 ≤ Real.log (1 / t)) :
    μ.real {ω | values M ω ≠ firstValues M (cutoff t) ω} ≤
      3 / t * Real.exp (-(Real.exp (-2) * (Real.log (1/t)) ^ 2 / 8)) := by
  let H := Real.log (1/t)
  let u := Real.sqrt t
  let b := ⌊1 / (u * H)⌋₊
  let L := ⌊H/u⌋₊
  let J := cutoff t
  have ht := h.pos
  have hu : 0 < u := Real.sqrt_pos.mpr ht
  have hut : u^2 = t := Real.sq_sqrt ht.le
  change 2 ≤ H at hH
  have hp : 0 < H := by linarith
  have huH : u * H ≤ 1 :=
    sqrt_mul_log_le ht H hp.le (Real.exp_log (by positivity))
  have hu1 : u ≤ 1 := by nlinarith
  have ht1 : t ≤ 1 := by nlinarith
  have hb : u * H * (b : ℝ) ≤ 1 := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)
  have hb' : 1 ≤ u * H * (b + 1 : ℝ) := by
    rw [mul_comm, ← div_le_iff₀ (by positivity)]
    exact (Nat.lt_floor_add_one _).le
  have hl : u * L ≤ H := by
    rw [mul_comm, ← le_div_iff₀ hu]
    exact Nat.floor_le (by positivity)
  have hl' : H / 2 ≤ u * L := by
    have hl0 : H < ((L : ℝ) + 1) * u := (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one _)
    nlinarith
  have hj : H ^ 3 ≤ u * J := by
    rw [mul_comm, ← div_le_iff₀ hu]
    exact Nat.le_ceil _
  have hlj : L ≤ J := by
    have he : H ≤ H ^ 3 := by nlinarith [mul_nonneg hp.le (show 0 ≤ H^2 - 1 by nlinarith)]
    have hle := le_of_mul_le_mul_left ((hl.trans he).trans hj) hu
    exact_mod_cast hle
  have hsmall : t * L * (b + 1 : ℝ) ≤ 2 := by
    calc
      _ = (u * L) * (u * ((b : ℝ) + 1)) := by rw [← hut]; ring
      _ ≤ H * (u * ((b : ℝ) + 1)) := mul_le_mul_of_nonneg_right hl (by positivity)
      _ ≤ 2 := by linarith
  have h1 : H ^ 2 / 4 ≤ t * (L : ℝ)^2 := by
    rw [← hut, ← mul_pow]
    nlinarith
  have h2 : H ^ 2 ≤ t * ((J : ℝ) + 1) * ((b : ℝ) + 1) := by
    calc
      _ ≤ H ^ 2 * (u * H * (b + 1 : ℝ)) := le_mul_of_one_le_right (by positivity) hb'
      _ = H ^ 3 * (u * (b + 1 : ℝ)) := by ring
      _ ≤ (u * (J + 1 : ℝ)) * (u * (b + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by rw [← hut]; ring
  have hb'' : (b : ℝ) ≤ 1 / t := by
    rw [le_div_iff₀ ht, mul_comm]
    exact (mul_le_mul_of_nonneg_right (show t ≤ u * H by nlinarith) (Nat.cast_nonneg b)).trans hb
  let z := Real.exp (-2) * H ^ 2 / 8
  have hz : z ≤ H ^ 2 := by
    have ha : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    unfold z
    nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg H)]
  refine (localization_bound h hlj hsmall).trans ?_
  calc
    _ ≤ (1 / t) * Real.exp (-z) + Real.exp (-z) / (t/2) := by
      apply add_le_add
      · apply mul_le_mul hb'' _ (Real.exp_pos _).le (by positivity)
        apply Real.exp_le_exp.mpr
        unfold z
        linarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-2)).le]
      · refine le_trans ?_ (div_le_div_of_nonneg_left (Real.exp_pos _).le
          (by positivity) (tail_denominator ht ht1 b))
        apply div_le_div_of_nonneg_right _ ((by positivity : 0 ≤ t/2).trans
          (tail_denominator ht ht1 b))
        apply Real.exp_le_exp.mpr
        linarith
    _ = 3 / t * Real.exp (-z) := by ring

/-- Any prescribed power is beaten past an explicit logarithmic threshold. -/
theorem localization_power (a : ℕ) (hH : 2 ≤ Real.log (1/t))
    (ha : ((a : ℝ) + 1) * 8 ≤ Real.exp (-2) * Real.log (1/t)) :
    μ.real {ω | values M ω ≠ firstValues M (cutoff t) ω} ≤ 3 * t ^ a := by
  have ht := h.pos
  let H := Real.log (1/t)
  have hp : 0 ≤ H := le_trans (by norm_num) hH
  have he : Real.exp (-H) = t := by
    rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 1/t), one_div, inv_inv]
  have hex : Real.exp (-(Real.exp (-2) * H ^ 2 / 8)) ≤ t ^ (a+1) := by
    conv_rhs => rw [← he, ← Real.exp_nat_mul, Nat.cast_succ]
    apply Real.exp_le_exp.mpr
    change ((a : ℝ) + 1) * 8 ≤ Real.exp (-2) * H at ha
    linarith [mul_le_mul_of_nonneg_right ha hp]
  refine (localization_explicit h hH).trans ?_
  exact (mul_le_mul_of_nonneg_left hex (show 0 ≤ 3 / t by positivity)).trans_eq
    (by rw [pow_succ]; field_simp; ring)

omit h in
theorem rows_of_exponentials {X : ℕ → Ω → ℝ}
    (hX : ScaledExponentials μ X) (ht : 0 < t) :
    GeometricRows μ (Window.Conditioning.row t X) t :=
  ⟨ht, Window.Conditioning.row_measurable hX t, Window.Conditioning.row_independent hX t,
    Window.Conditioning.row_mass hX ht⟩

omit h in
theorem localization_of_exponentials {X : ℕ → Ω → ℝ}
    (hX : ScaledExponentials μ X) (ht : 0 < t) (a : ℕ)
    (hH : 2 ≤ Real.log (1/t))
    (ha : ((a : ℝ) + 1) * 8 ≤ Real.exp (-2) * Real.log (1/t)) :
    μ.real {ω | values (Window.Conditioning.row t X) ω ≠
      firstValues (Window.Conditioning.row t X) (cutoff t) ω} ≤ 3 * t ^ a :=
  localization_power (rows_of_exponentials hX ht) a hH ha


/- The same quantitative conclusion after conditioning on size, using only
a polynomial lower bound for the size probability. That lower bound is an
input here, not an assumed uniform local limit theorem. -/
omit h in
theorem localization_given_size {X : ℕ → Ω → ℝ}
    (hX : ScaledExponentials μ X) (ht : 0 < t) (n a d : ℕ)
    (hH : 2 ≤ Real.log (1/t))
    (ha : (((a + d : ℕ) : ℝ) + 1) * 8 ≤ Real.exp (-2) * Real.log (1/t))
    (hsize : t ^ d ≤ μ.real (Window.Conditioning.sizeEvent t X n)) :
    μ.real ({ω | values (Window.Conditioning.row t X) ω ≠
      firstValues (Window.Conditioning.row t X) (cutoff t) ω} ∩
      Window.Conditioning.sizeEvent t X n) / μ.real (Window.Conditioning.sizeEvent t X n) ≤
      3 * t ^ a := by
  apply (div_le_iff₀ ((pow_pos ht d).trans_le hsize)).mpr
  refine (measureReal_mono inter_subset_left).trans
    ((localization_of_exponentials hX ht (a+d) hH ha).trans ?_)
  rw [pow_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hsize (by positivity)

omit h in
/-- For the exponential coupling the complete occupied set is localized with
error o(t^a), for every natural a, as t decreases to zero. -/
theorem localization_limit {X : ℕ → Ω → ℝ} (hX : ScaledExponentials μ X) (a : ℕ) :
    Tendsto (fun u : ℝ => μ.real {ω | values (Window.Conditioning.row u X) ω ≠
      firstValues (Window.Conditioning.row u X) (cutoff u) ω} / u ^ a)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlog : Tendsto (fun u : ℝ => Real.log (1/u)) (𝓝[>] (0 : ℝ)) atTop := by
    simp_rw [one_div, Real.log_inv]
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually
      (eventually_le_atBot (-b))] with u hu
    change Real.log u ≤ -b at hu
    linarith
  have hr : Tendsto (fun u : ℝ => 3 * u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using
      (show Tendsto (fun u : ℝ => u) (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul 3
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact div_nonneg measureReal_nonneg (pow_nonneg (le_of_lt hu) a)
  · filter_upwards [self_mem_nhdsWithin, hlog.eventually (eventually_ge_atTop 2),
      hlog.eventually (eventually_ge_atTop
        (((((a+1 : ℕ) : ℝ) + 1) * 8) / Real.exp (-2)))] with u hu hul hua
    have ht : 0 < u := hu
    apply (div_le_iff₀ (pow_pos ht a)).mpr
    have ha : (((a+1 : ℕ) : ℝ) + 1) * 8 ≤ Real.exp (-2) * Real.log (1/u) := by
      rw [mul_comm (Real.exp (-2)), ← div_le_iff₀ (Real.exp_pos _)]
      exact hua
    exact (localization_of_exponentials hX ht (a+1) hul ha).trans_eq (by ring)

end Window.Localization
