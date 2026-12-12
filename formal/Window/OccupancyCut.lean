import Window.Predictable
import Window.BlocksData

/-!
Deleting the first k rows from the occupied set (§6). We center each
test against its own mean. With |w| ≤ B the unscaled difference has
variance at most 2 B² k. A direct decomposition into categorical
martingale differences treats collisions across the cut.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Classical
namespace Window.OccupancyCut
open Window.Model Window.Localization Window.Deletion
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {M : ℕ → Ω → ℕ} {u : ℝ} {k J j m : ℕ} {s : Finset ℕ} {w : ℕ → ℝ}

/-- Absence in the half-open row interval [k,j). -/
def skip (M : ℕ → Ω → ℕ) (k j m : ℕ) (ω : Ω) : ℝ :=
  if ∃ i ∈ Finset.Ico k j, M i ω = m then 0 else 1

def lateSum (M : ℕ → Ω → ℕ) (k J : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (ω : Ω) :=
  ∑ m ∈ s, w m * (1 - skip M k J m ω)

def delta (M : ℕ → Ω → ℕ) (k j m : ℕ) (ω : Ω) :=
  miss M j m ω - (if k ≤ j then skip M k j m ω else 0)

def coefficient (M : ℕ → Ω → ℕ) (u : ℝ) (k J : ℕ) (w : ℕ → ℝ) (j m : ℕ) (ω : Ω) :=
  w m * delta M k j m ω * survive u (j+1) J m

omit [MeasurableSpace Ω] in
private theorem skip_past (M : ℕ → Ω → ℕ) (k j m : ℕ) : Past M j (skip M k j m) := by
  refine ⟨fun ω η he => ?_, ⟨1, fun ω => ?_⟩⟩
  · have h (i : ℕ) (hi : i ∈ Finset.Ico k j) := he i (Finset.mem_Ico.mp hi).2
    have heq : (∃ i ∈ Finset.Ico k j, M i ω = m) ↔ ∃ i ∈ Finset.Ico k j, M i η = m :=
      ⟨fun ⟨i,hi,hm⟩ => ⟨i,hi,(h i hi).symm.trans hm⟩,
       fun ⟨i,hi,hm⟩ => ⟨i,hi,(h i hi).trans hm⟩⟩
    simp only [skip,heq]
  · unfold skip
    split <;> simp

omit [MeasurableSpace Ω] in
private theorem delta_past (M : ℕ → Ω → ℕ) (k j m : ℕ) : Past M j (delta M k j m) := by
  unfold delta
  by_cases h : k ≤ j
  · simp only [if_pos h]
    exact (miss_past M j m).sub (skip_past _ _ _ _)
  · simp only [if_neg h,sub_zero]
    exact miss_past M j m

omit [MeasurableSpace Ω] in
private theorem coefficient_past (M : ℕ → Ω → ℕ) (u : ℝ) (k J : ℕ) (s : Finset ℕ)
    (w : ℕ → ℝ) : ∀ j, ∀ m ∈ s, Past M j (coefficient M u k J w j m) :=
  fun j m _ => ((Past.const _).mul (delta_past M k j m)).mul (Past.const _)

omit [MeasurableSpace Ω] in
private theorem skip_succ (M : ℕ → Ω → ℕ) (hj : k ≤ j) (m : ℕ) (ω : Ω) :
    skip M k (j+1) m ω = skip M k j m ω * (1 - hit M j m ω) := by
  have he : (∃ i ∈ Finset.Ico k (j+1), M i ω = m) ↔
      (∃ i ∈ Finset.Ico k j, M i ω = m) ∨ M j ω = m := by
    simp only [Finset.mem_Ico]
    constructor
    · rintro ⟨i,⟨hl,hu⟩,he⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with h | rfl
      · exact Or.inl ⟨i,⟨hl,h⟩,he⟩
      · exact Or.inr he
    · rintro (⟨i,⟨hl,hu⟩,he⟩|h)
      · exact ⟨i,⟨hl,Nat.lt_succ_of_lt hu⟩,he⟩
      · exact ⟨j,⟨hj,Nat.lt_succ_self _⟩,h⟩
  by_cases h₁ : ∃ i ∈ Finset.Ico k j, M i ω = m <;>
    by_cases h₂ : M j ω = m <;> simp only [skip,hit,he,h₁,h₂] <;> simp

omit [MeasurableSpace Ω] in
private theorem reveal_late (M : ℕ → Ω → ℕ) (u : ℝ) (hcut : k ≤ J) (m : ℕ) (ω : Ω) :
    (∑ j ∈ Finset.range J, (if k ≤ j then skip M k j m ω else 0) *
      survive u (j+1) J m * (hit M j m ω - mass u j m)) =
      survive u k J m - skip M k J m ω := by
  let F := fun j => -(skip M k j m ω * survive u j J m)
  rw [← Finset.sum_range_add_sum_Ico _ hcut]
  have hzero : (∑ j ∈ Finset.range k, (if k ≤ j then skip M k j m ω else 0) *
      survive u (j+1) J m * (hit M j m ω - mass u j m)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [if_neg (not_le.mpr (Finset.mem_range.mp hj)),zero_mul,zero_mul]
  rw [hzero,zero_add]
  refine Eq.trans (b := ∑ j ∈ Finset.Ico k J, (F (j+1) - F j)) ?_ ?_
  · refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hj
    simp only [F,if_pos hl]
    rw [skip_succ M hl, survive_split u m hu]
    ring
  · rw [Finset.sum_Ico_sub F hcut]
    have hs : skip M k k m ω = 1 := by simp [skip]
    have he : survive u J J m = 1 := by simp [survive]
    unfold F
    rw [hs,he]
    ring

omit [MeasurableSpace Ω] in
private theorem identity (M : ℕ → Ω → ℕ) (u : ℝ) (hcut : k ≤ J)
    (s : Finset ℕ) (w : ℕ → ℝ) (ω : Ω) :
    mart M u s (coefficient M u k J w) J ω =
      (Occupancy.weighted M J s w ω - lateSum M k J s w ω) -
      ∑ m ∈ s, w m * (survive u k J m - survive u 0 J m) := by
  unfold mart jump Occupancy.weighted lateSum
  rw [Finset.sum_comm,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have he : (Occupancy.hit M J m).indicator (fun _ => w m) ω =
      w m * (1 - miss M J m ω) := by
    simp only [Set.indicator_apply, Occupancy.hit_iff,miss]
    split <;> simp
  rw [he]
  have hdiff := congrArg₂ (·-·) (reveal M u J m ω) (reveal_late M u hcut m ω)
  dsimp only at hdiff
  rw [← Finset.sum_sub_distrib] at hdiff
  refine Eq.trans (b := w m * (survive u 0 J m - miss M J m ω -
    (survive u k J m - skip M k J m ω))) ?_ (by ring)
  rw [← hdiff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold coefficient delta
  ring

variable (h : GeometricRows μ M u)
include h

theorem centered_difference (hcut : k ≤ J) (s : Finset ℕ) (w : ℕ → ℝ) (ω : Ω) :
    (Occupancy.weighted M J s w ω - ∫ η, Occupancy.weighted M J s w η ∂μ) -
      (lateSum M k J s w ω - ∫ η, lateSum M k J s w η ∂μ) =
      mart M u s (coefficient M u k J w) J ω := by
  have hi := (Occupancy.weighted_L2 h J s w).integrable one_le_two
  have hl : Integrable (lateSum M k J s w) μ := by
    apply integrable_finset_sum
    exact fun m _ => ((Past.const _).mul ((Past.const _).sub (skip_past M k J m))).int h
  have hm := mart_mean h (coefficient_past M u k J s w) J
  simp_rw [identity M u hcut s w] at hm
  have hh : Integrable (fun ω => Occupancy.weighted M J s w ω - lateSum M k J s w ω) μ :=
    hi.sub hl
  rw [integral_sub hh (integrable_const _),integral_sub hi hl, integral_const,
    measureReal_univ_eq_one,one_smul] at hm
  rw [identity M u hcut]
  linarith

variable {B : ℝ}

omit h [MeasurableSpace Ω] in
private theorem late_delta (M : ℕ → Ω → ℕ) (hj : k ≤ j) (m : ℕ) (ω : Ω) :
    delta M k j m ω ^ 2 ≤
      (Occupancy.hit M k m).indicator (fun _ => (1:ℝ)) ω := by
  have he : (∃ i < j, M i ω = m) ↔ (∃ i < k, M i ω = m) ∨
      (∃ i ∈ Finset.Ico k j, M i ω = m) := by
    constructor
    · rintro ⟨i,hi,hm⟩
      rcases lt_or_ge i k with hil|hil
      · exact Or.inl ⟨i,hil,hm⟩
      · exact Or.inr ⟨i,Finset.mem_Ico.mpr ⟨hil,hi⟩,hm⟩
    · rintro (⟨i,hi,hm⟩ | ⟨i,hi,hm⟩)
      · exact ⟨i,hi.trans_le hj,hm⟩
      · exact ⟨i,(Finset.mem_Ico.mp hi).2,hm⟩
  simp only [delta,if_pos hj,miss,skip,Set.indicator_apply,Occupancy.hit_iff,he]
  by_cases h₁ : ∃ i < k, M i ω = m <;>
    by_cases h₂ : ∃ i ∈ Finset.Ico k j, M i ω = m <;>
    simp only [h₁,h₂] <;> norm_num

private theorem before_bound (hj : j < k) (hw : |w m| ≤ B) (J : ℕ) :
    (∫ ω, coefficient M u k J w j m ω ^ 2 ∂μ) ≤ B^2 := by
  have hs := survive_bounds h (j+1) J m
  have hv : ∀ ω, coefficient M u k J w j m ω ^ 2 ≤ B^2 := by
    intro ω
    have hd : |delta M k j m ω| ≤ 1 := by
      simp only [delta, if_neg (not_le.mpr hj), sub_zero,miss]
      split <;> simp
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [coefficient,abs_mul,abs_mul,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_right (by positivity) hs.2).trans
      ((mul_le_of_le_one_right (abs_nonneg _) hd).trans hw)
  have hi := ((coefficient_past M u k J {m} w j m (by simp)).sq.int h)
  simpa using integral_mono hi (integrable_const (B^2)) hv

private theorem after_bound (hj : k ≤ j) (hw : |w m| ≤ B) (J : ℕ) :
    (∫ ω, coefficient M u k J w j m ω ^ 2 ∂μ) ≤
      μ.real (Occupancy.hit M k m) * (B^2 * survive u (j+1) J m) := by
  have hs := survive_bounds h (j+1) J m
  let C := B^2 * survive u (j+1) J m
  let A := Occupancy.hit M k m
  have hm : MeasurableSet A := Occupancy.hit_meas h _ _
  have hi := ((coefficient_past M u k J {m} w j m (by simp)).sq.int h)
  have hv : ∀ ω, coefficient M u k J w j m ω ^ 2 ≤ A.indicator (fun _ => C) ω := by
    intro ω
    have hh := late_delta M hj m ω
    change _ ≤ A.indicator (fun _ => (1:ℝ)) ω at hh
    have h1 : w m ^ 2 ≤ B^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hw 2
    have h2 : survive u (j+1) J m ^ 2 ≤ survive u (j+1) J m := by nlinarith [hs.1,hs.2]
    rw [coefficient,mul_pow,mul_pow]
    have hnon : 0 ≤ A.indicator (fun _ => (1:ℝ)) ω := (sq_nonneg _).trans hh
    refine (mul_le_mul (mul_le_mul h1 hh (sq_nonneg _) (sq_nonneg _))
      h2 (sq_nonneg _) (mul_nonneg (sq_nonneg _) hnon)).trans ?_
    by_cases ha : ω ∈ A <;> simp [Set.indicator,ha,C]
  refine (integral_mono hi ((integrable_const C).indicator hm) hv).trans_eq ?_
  rw [integral_indicator_const C hm, smul_eq_mul]

private theorem early_hits (k : ℕ) (s : Finset ℕ) :
    (∑ m ∈ s, μ.real (Occupancy.hit M k m)) ≤ k := by
  have hb (m) : μ.real (Occupancy.hit M k m) ≤
      ∑ j ∈ Finset.range k, mass u j m := by
    have he : Occupancy.hit M k m = ⋃ j ∈ Finset.range k, {ω | M j ω = m} := by
      ext ω
      simp only [Occupancy.hit_iff,mem_iUnion,Finset.mem_range,mem_setOf_eq]
      exact ⟨fun ⟨j,hj,he⟩ => ⟨j,hj,he⟩,fun ⟨j,hj,he⟩ => ⟨j,hj,he⟩⟩
    rw [he]
    refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
    exact Finset.sum_congr rfl fun j _ => h.prob j m
  refine (Finset.sum_le_sum (s := s) fun m _ => hb m).trans ?_
  rw [Finset.sum_comm]
  simpa using Finset.sum_le_card_nsmul (Finset.range k)
    (fun j => ∑ m ∈ s, mass u j m) 1 (fun j _ => Predictable.mass_sum_le h j s)

private theorem coefficient_sum (hcut : k ≤ J) (hw : ∀ m ∈ s, |w m| ≤ B) :
    (∑ j ∈ Finset.range J, ∑ m ∈ s,
      (∫ ω, coefficient M u k J w j m ω ^ 2 ∂μ) * mass u j m) ≤
      2 * (k:ℝ) * B^2 := by
  rw [← Finset.sum_range_add_sum_Ico _ hcut,
    show 2*(k:ℝ)*B^2 = k*B^2 + k*B^2 by ring]
  apply add_le_add
  · refine (Finset.sum_le_card_nsmul (Finset.range k) _ (B^2) ?_).trans_eq
      (by rw [Finset.card_range,nsmul_eq_mul])
    intro j hj
    refine le_trans ?_ (mul_le_of_le_one_right (sq_nonneg B) (Predictable.mass_sum_le h j s))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_right
      (before_bound h (Finset.mem_range.mp hj) (hw m hm) J) (mass_nonneg h.pos j m)
  · rw [Finset.sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (early_hits h k s) (sq_nonneg B))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm => ?_
    have hb := mul_nonneg (measureReal_nonneg (μ := μ) (s := Occupancy.hit M k m))
      (sq_nonneg B)
    refine le_trans ?_ (mul_le_of_le_one_right hb (Predictable.suffix_sum h J m))
    rw [Finset.mul_sum]
    have hs : Finset.Ico k J ⊆ Finset.range J :=
      fun _ hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _ =>
      mul_nonneg hb (mul_nonneg (survive_bounds h (j+1) J m).1 (mass_nonneg h.pos j m))))
    refine Finset.sum_le_sum fun j hj => ?_
    refine (mul_le_mul_of_nonneg_right (after_bound h (Finset.mem_Ico.mp hj).1 (hw m hm) J)
      (mass_nonneg h.pos j m)).trans_eq ?_
    ring

theorem finite_bound (hcut : k ≤ J) (hw : ∀ m ∈ s, |w m| ≤ B) :
    (∫ ω, ((Occupancy.weighted M J s w ω - ∫ η, Occupancy.weighted M J s w η ∂μ) -
      (lateSum M k J s w ω - ∫ η, lateSum M k J s w η ∂μ)) ^ 2 ∂μ) ≤
        2 * (k:ℝ) * B^2 := by
  simp_rw [centered_difference h hcut s w]
  exact (mart_square h (coefficient_past M u k J s w) J).trans (coefficient_sum h hcut hw)

omit h
variable {E : ℕ → Ω → ℝ} {n : ℕ}

/-- The centered statistic of §6, computed on rows 0 to J−1 when k=0,
    or on rows k to J−1 for an arbitrary deletion cutoff k. -/
def test (μ : Measure Ω) (E : ℕ → Ω → ℝ) (f : Vague.Test) (n k : ℕ) (ω : Ω) :=
  let U := lateSum (Local.rows E n) k (RankTransfer.J n) (Finset.Icc 1 n)
    (fun m => Vague.extendZero f (eps n * m))
  Real.sqrt (eps n) * (U ω - ∫ η, U η ∂μ)

omit [MeasurableSpace Ω] in
theorem late_zero (M : ℕ → Ω → ℕ) (J : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) :
    lateSum M 0 J s w = Occupancy.weighted M J s w := by
  funext ω
  unfold lateSum Occupancy.weighted
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [skip, Nat.Ico_zero_eq_range, Finset.mem_range, Set.indicator_apply, Occupancy.hit_iff]
  split <;> simp

theorem scaled_bound (hE : RankWeak.UnitRows μ E)
    (hn : 0 < n) (hcut : k ≤ RankTransfer.J n) (f : Vague.Test)
    (hb : ∀ x, |Vague.extendZero f x| ≤ B) :
    Integrable (fun ω => (test μ E f n 0 ω - test μ E f n k ω)^2) μ ∧
    (∫ ω, (test μ E f n 0 ω - test μ E f n k ω)^2 ∂μ) ≤ 2*B^2 * (eps n * k) := by
  let w := fun m : ℕ => Vague.extendZero f (eps n*m)
  let M := Local.rows E n
  let J := RankTransfer.J n
  let s := Finset.Icc 1 n
  have he : GeometricRows μ M (t n) := rows_of_exponentials hE.scaled (t_pos hn)
  have hpos : 0 ≤ eps n := Real.sqrt_nonneg _
  have hbound := finite_bound he hcut (s := s) (w := w) (fun m _ => hb _)
  have hs (ω) : (test μ E f n 0 ω - test μ E f n k ω)^2 =
      eps n * ((Occupancy.weighted M J s w ω - ∫ η, Occupancy.weighted M J s w η ∂μ) -
        (lateSum M k J s w ω - ∫ η, lateSum M k J s w η ∂μ))^2 := by
    simp only [test,late_zero,← mul_sub, mul_pow,Real.sq_sqrt hpos]
    rfl
  simp_rw [hs]
  constructor
  · have hk : k ≤ J := hcut
    simp_rw [centered_difference he hk s w]
    exact ((mart_past (t n) (coefficient_past M (t n) k J s w) J).sq.int he).const_mul _
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hbound hpos).trans_eq (by ring)

/-- The deletion error goes to zero in mean square at the actual cutoff. -/
theorem limit (hE : RankWeak.UnitRows μ E) (f : Vague.Test) :
    Tendsto (fun n => ∫ ω,
      (test μ E f n 0 ω - test μ E f n (Blocks.k n) ω)^2 ∂μ) atTop (𝓝 0) := by
  obtain ⟨_,B,_,_,hb,_⟩ := Predictable.test_bounds f
  have hlim := Blocks.k_small.const_mul (2*B^2)
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop (0:ℕ), Kernel.tendsto_H.eventually
    (eventually_ge_atTop (1:ℝ))] with n hn hh
  exact (scaled_bound hE hn (Blocks.k_le_J hn hh) f hb).2

end Window.OccupancyCut
