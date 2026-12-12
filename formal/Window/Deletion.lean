import Window.DeletionBase

/-!
Finite bin comparison. Reveal the rows in order. In bin m the predictable
coefficient before row j is (no earlier hit) times (probability of no later
hit), minus the indicator of j < K. The weighted martingale at J is exactly
the centered difference of the occupation sum and the first K row sum.
-/

noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Window.Deletion
open Window.Localization
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {M : ℕ → Ω → ℕ} {t : ℝ} {K J j m : ℕ}

def miss (M : ℕ → Ω → ℕ) (j m : ℕ) (ω : Ω) : ℝ :=
  if ∃ i < j, M i ω = m then 0 else 1

def survive (t : ℝ) (a b m : ℕ) := ∏ i ∈ Finset.Ico a b, (1 - mass t i m)

def early (K j : ℕ) : ℝ := if j < K then 1 else 0

def coeff (M : ℕ → Ω → ℕ) (t : ℝ) (K J j m : ℕ) (ω : Ω) :=
  miss M j m ω * survive t (j+1) J m - early K j

def weighted (M : ℕ → Ω → ℕ) (t : ℝ) (K J : ℕ) (w : ℕ → ℝ) (j m : ℕ) (ω : Ω) :=
  w m * coeff M t K J j m ω

def discrepancy (M : ℕ → Ω → ℕ) (K J : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (ω : Ω) :=
  ∑ m ∈ s, w m * (1 - miss M J m ω - ∑ j ∈ Finset.range K, hit M j m ω)

def expected (t : ℝ) (K J : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) :=
  ∑ m ∈ s, w m * (1 - survive t 0 J m - ∑ j ∈ Finset.range K, mass t j m)

omit [MeasurableSpace Ω] in
theorem miss_past (M : ℕ → Ω → ℕ) (j m : ℕ) : Past M j (miss M j m) := by
  refine ⟨fun ω η he => ?_, ⟨1, fun ω => ?_⟩⟩
  · have heq : (∃ i < j, M i ω = m) ↔ ∃ i < j, M i η = m :=
      ⟨fun ⟨i,hi,hm⟩ => ⟨i,hi,(he i hi).symm.trans hm⟩,
       fun ⟨i,hi,hm⟩ => ⟨i,hi,(he i hi).trans hm⟩⟩
    simp only [miss,heq]
  · unfold miss
    split <;> simp

omit [MeasurableSpace Ω] in
theorem coeff_past (M : ℕ → Ω → ℕ) (t : ℝ) (K J j m : ℕ) : Past M j (coeff M t K J j m) :=
  ((miss_past M j m).mul (Past.const _)).sub (Past.const _)

omit [MeasurableSpace Ω] in
theorem weighted_past (M : ℕ → Ω → ℕ) (t : ℝ) (K J : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) :
    ∀ j, ∀ m ∈ s, Past M j (weighted M t K J w j m) :=
  fun j m _ => (Past.const _).mul (coeff_past M t K J j m)

omit [MeasurableSpace Ω] in
theorem miss_succ (M : ℕ → Ω → ℕ) (j m : ℕ) (ω : Ω) :
    miss M (j+1) m ω = miss M j m ω * (1-hit M j m ω) := by
  have he : (∃ i < j+1, M i ω = m) ↔ (∃ i < j, M i ω = m) ∨ M j ω = m := by
    constructor
    · rintro ⟨i,hi,he⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
      · exact Or.inl ⟨_,h,he⟩
      · exact Or.inr he
    · rintro (⟨i,hi,he⟩|h)
      · exact ⟨_, Nat.lt_succ_of_lt hi, he⟩
      · exact ⟨j, Nat.lt_succ_self _,h⟩
  unfold miss hit
  by_cases h₁ : ∃ i < j, M i ω = m <;> by_cases h₂ : M j ω = m <;> simp [he,h₁,h₂]

theorem survive_next (t : ℝ) (j m : ℕ) :
    survive t 0 (j+1) m = survive t 0 j m * (1 - mass t j m) :=
  Finset.prod_Ico_succ_top (Nat.zero_le j) _

theorem survive_split (t : ℝ) (m : ℕ) (hj : j < J) :
    survive t j J m = (1 - mass t j m) * survive t (j+1) J m := by
  unfold survive
  rw [← Finset.prod_Ico_consecutive _ (Nat.le_succ j) hj]
  simp

omit [MeasurableSpace Ω] in
theorem reveal (M : ℕ → Ω → ℕ) (t : ℝ) (J m : ℕ) (ω : Ω) :
    (∑ j ∈ Finset.range J, miss M j m ω * survive t (j+1) J m *
      (hit M j m ω - mass t j m)) = survive t 0 J m - miss M J m ω := by
  let g := fun j => -(miss M j m ω * survive t j J m)
  have he : ∀ j ∈ Finset.range J, miss M j m ω * survive t (j+1) J m *
      (hit M j m ω - mass t j m) = g (j+1) - g j := by
    intro j hj
    unfold g
    rw [miss_succ, survive_split t m (Finset.mem_range.mp hj)]
    ring
  rw [Finset.sum_congr rfl he, Finset.sum_range_sub]
  simp [g,miss,survive, sub_eq_add_neg,add_comm]

omit [MeasurableSpace Ω] in
theorem centered_decomposition (M : ℕ → Ω → ℕ) (t : ℝ) (hK : K ≤ J)
    (s : Finset ℕ) (w : ℕ → ℝ) (ω : Ω) :
    mart M t s (weighted M t K J w) J ω =
      discrepancy M K J s w ω - expected t K J s w := by
  unfold mart jump weighted coeff discrepancy expected
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  have he : (∑ j ∈ Finset.range J, early K j * (hit M j m ω - mass t j m)) =
      ∑ j ∈ Finset.range K, (hit M j m ω - mass t j m) := by
    rw [← Finset.sum_range_add_sum_Ico _ hK]
    have h0 : (∑ j ∈ Finset.Ico K J, early K j * (hit M j m ω - mass t j m)) = 0 :=
      Finset.sum_eq_zero fun _ hj => by
        rw [early, if_neg (not_lt.mpr (Finset.mem_Ico.mp hj).1), zero_mul]
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun j hj => by
      rw [early, if_pos (Finset.mem_range.mp hj), one_mul]
  simp_rw [mul_assoc (w m), sub_mul]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, reveal, he, Finset.sum_sub_distrib]
  ring

variable (h : GeometricRows μ M t)
include h

theorem miss_mean (k m : ℕ) :
    (∫ ω, miss M k m ω ∂μ) = survive t 0 k m := by
  induction k with
  | zero => simp [miss,survive]
  | succ j ih =>
    have hm := miss_past M j m
    have hh := (hm.mono (Nat.le_succ j)).mul (past_hit M (Nat.lt_succ_self j) m)
    simp_rw [miss_succ, mul_sub, mul_one]
    rw [integral_sub (hm.int h) (hh.int h), past_times_hit h hm, ih, survive_next]
    ring

theorem discrepancy_mean (hK : K ≤ J) (s : Finset ℕ) (w : ℕ → ℝ) :
    (∫ ω, discrepancy M K J s w ω ∂μ) = expected t K J s w := by
  let Z := mart M t s (weighted M t K J w) J
  have he (ω) : discrepancy M K J s w ω = Z ω + expected t K J s w :=
    (sub_eq_iff_eq_add.mp (centered_decomposition M t hK s w ω).symm)
  have hi : Integrable Z μ := (mart_past t (weighted_past M t K J s w) J).int h
  have hm : (∫ ω, Z ω ∂μ) = 0 := mart_mean h (weighted_past M t K J s w) J
  simp_rw [he]
  rw [integral_add hi (integrable_const _), hm, integral_const]
  simp

theorem survive_bounds (a b m : ℕ) : 0 ≤ survive t a b m ∧ survive t a b m ≤ 1 := by
  have h0 (i) : 0 ≤ 1 - mass t i m := sub_nonneg.mpr (by rw [← h.prob]; exact measureReal_le_one)
  exact ⟨Finset.prod_nonneg (fun i _ => h0 i),
    Finset.prod_le_one (fun i _ => h0 i) (fun i _ => sub_le_self _ (mass_nonneg h.pos i m))⟩

omit h [IsProbabilityMeasure μ] in
theorem survive_cost (a m : ℕ) :
    (∑ j ∈ Finset.range a, survive t 0 j m * mass t j m) = 1 - survive t 0 a m := by
  induction a with
  | zero => simp [survive]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, survive_next]
    ring

theorem early_sq (hJ : j < J) (hj : j < K) (m : ℕ) :
    (∫ ω, coeff M t K J j m ω ^ 2 ∂μ) ≤
      min 1 (∑ i ∈ Finset.range J, mass t i m) := by
  let b := survive t (j+1) J m
  let Y := fun ω => miss M j m ω * b
  have hb : 0 ≤ b ∧ b ≤ 1 := survive_bounds h _ _ _
  have hy : Past M j Y := (miss_past M j m).mul (Past.const _)
  have he : (∫ ω, coeff M t K J j m ω ^ 2 ∂μ) ≤ 1 - survive t 0 j m * b := by
    have hle (ω) : coeff M t K J j m ω ^ 2 ≤ 1 - Y ω := by
      have hb' : 0 ≤ Y ω ∧ Y ω ≤ 1 := by unfold Y miss; split <;> simp [hb]
      change (Y ω - early K j)^2 ≤ _
      rw [early, if_pos hj]
      nlinarith [mul_nonneg hb'.1 (sub_nonneg.mpr hb'.2)]
    refine (integral_mono ((coeff_past M t K J j m).sq.int h)
      (((Past.const 1).sub hy).int h) hle).trans_eq ?_
    rw [integral_sub (integrable_const _) (hy.int h),integral_const]
    unfold Y
    rw [integral_mul_const,miss_mean h]
    simp
  have ha := survive_bounds h 0 j m
  refine he.trans (le_min (sub_le_self _ (mul_nonneg ha.1 hb.1)) ?_)
  have hs : survive t 0 J m ≤ survive t 0 j m * b := by
    have hsplit : survive t 0 J m = survive t 0 j m * survive t j J m :=
      (Finset.prod_Ico_consecutive _ (Nat.zero_le j) hJ.le).symm
    rw [hsplit, survive_split t m hJ]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hb.1 (sub_le_self _ (mass_nonneg h.pos j m))) ha.1
  refine (sub_le_sub_left hs _).trans ?_
  rw [← survive_cost J m]
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (mass_nonneg h.pos _ _)
    (survive_bounds h _ _ _).2

theorem late_sq (hj : K ≤ j) (J m : ℕ) :
    (∫ ω, coeff M t K J j m ω ^ 2 ∂μ) ≤ survive t 0 j m := by
  have hb := survive_bounds h (j+1) J m
  rw [← miss_mean h j m]
  apply integral_mono ((coeff_past M t K J j m).sq.int h) ((miss_past M j m).int h)
  intro ω
  unfold coeff early
  simp only [if_neg (not_lt.mpr hj),sub_zero]
  unfold miss
  split
  · simp
  · rw [one_mul]
    exact pow_le_one₀ hb.1 hb.2

/-- Cost of a collision in the first K rows, plus the cost of a new bin
    supplied by the later rows. -/
def cost (t : ℝ) (K J m : ℕ) :=
  (∑ j ∈ Finset.range K, mass t j m) * min 1 (∑ j ∈ Finset.range J, mass t j m) +
    min 1 (∑ j ∈ Finset.Ico K J, mass t j m)

theorem coeff_total (hK : K ≤ J) (m : ℕ) :
    (∑ j ∈ Finset.range J, (∫ ω, coeff M t K J j m ω ^ 2 ∂μ) * mass t j m) ≤
      cost t K J m := by
  rw [← Finset.sum_range_add_sum_Ico _ hK, cost, Finset.sum_mul]
  refine add_le_add (Finset.sum_le_sum fun j hj => ?_) ?_
  · have hj' := Finset.mem_range.mp hj
    rw [mul_comm _ (mass t j m)]
    exact mul_le_mul_of_nonneg_left (early_sq h (hj'.trans_le hK) hj' m)
      (mass_nonneg h.pos _ _)
  · refine le_trans (b := ∑ j ∈ Finset.Ico K J, survive t 0 j m * mass t j m)
      (Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_right (late_sq h (Finset.mem_Ico.mp hj).1 J m)
          (mass_nonneg h.pos _ _)) ?_
    refine le_min ?_ (Finset.sum_le_sum fun j _ =>
      mul_le_of_le_one_left (mass_nonneg h.pos _ _) (survive_bounds h _ _ _).2)
    have hs : Finset.Ico K J ⊆ Finset.range J :=
      fun _ hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
    refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _ =>
      mul_nonneg (survive_bounds h 0 j m).1 (mass_nonneg h.pos j m))).trans ?_
    rw [survive_cost]
    exact sub_le_self _ (survive_bounds h _ _ _).1

/-- Finite variance estimate with the actual expectation as center. -/
theorem centered_square (hK : K ≤ J) (s : Finset ℕ) (w : ℕ → ℝ) :
    (∫ ω, (discrepancy M K J s w ω - ∫ η, discrepancy M K J s w η ∂μ)^2 ∂μ) ≤
      ∑ m ∈ s, w m ^ 2 * cost t K J m := by
  simp_rw [discrepancy_mean h hK s w, ← centered_decomposition M t hK s w]
  refine (mart_square h (weighted_past M t K J s w) J).trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro m _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (coeff_total h hK m) (sq_nonneg (w m)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [weighted, mul_pow, integral_const_mul, mul_assoc, le_refl]

theorem discrepancy_int (hK : K ≤ J) (s : Finset ℕ) (w : ℕ → ℝ) :
    Integrable (discrepancy M K J s w) μ := by
  have he : discrepancy M K J s w =
      fun ω => mart M t s (weighted M t K J w) J ω + expected t K J s w := by
    funext ω
    exact sub_eq_iff_eq_add.mp (centered_decomposition M t hK s w ω).symm
  rw [he]
  exact ((mart_past t (weighted_past M t K J s w) J).add (Past.const _)).int h

end Window.Deletion
