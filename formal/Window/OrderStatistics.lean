import Window.RankTail

/-! The products of §4 stated directly for the decreasing rearrangement.
Here rank zero denotes the maximum and rank one the second largest value.
All statements are for the limiting independent random variables. -/

noncomputable section
open Window.Extremes Window.Vague Filter Set MeasureTheory
open scoped ENNReal
namespace Window.OrderStatistics
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {x : ℝ} (h : ScaledExponentials μ X)

def statistic (X : ℕ → Ω → ℝ) (r : ℕ) (ω : Ω) := sorted (fun j => X j ω) r

include h
theorem rank_event (hx : 0 < x) (r : ℕ) :
    {ω | statistic X r ω ≤ x} =ᵐ[μ]
      {ω | (above X x ω).Finite ∧ (above X x ω).ncard < r + 1} := by
  filter_upwards [lp_ae h (show 1 < (2:ℝ) by norm_num), no_ties h,
    finite_above h hx] with ω hs he hf
  let y : Seq 2 := ⟨fun j => X j ω, memℓp_gen (by simpa using hs)⟩
  have hk := lt_sorted_iff (p := 2) (by norm_num) y he.injOn hx r
  change x < statistic X r ω ↔ r < (above X x ω).ncard at hk
  apply propext
  change statistic X r ω ≤ x ↔ (above X x ω).Finite ∧ (above X x ω).ncard < r+1
  rw [← not_lt, hk, not_lt, and_iff_right hf, Nat.lt_succ_iff]

theorem cdf (hx : 0 < x) (r : ℕ) :
    μ.real {ω | statistic X r ω ≤ x} =
      ∑ k ∈ Finset.range (r+1), μ.real (exactly X x k) := by
  rw [measureReal_congr (rank_event h hx r), rank_cdf h]

theorem largest (hx : 0 < x) :
    μ.real {ω | statistic X 0 ω ≤ x} = ∏' j, (1 - q x j) := by
  rw [← maximum_cdf h hx]
  apply measureReal_congr
  filter_upwards [rank_event h hx 0, finite_above h hx] with ω he hf
  rw [he]
  apply propext
  change (above X x ω).Finite ∧ (above X x ω).ncard < 0+1 ↔ ∀ j, X j ω ≤ x
  rw [and_iff_right hf, Nat.lt_succ_iff, Nat.le_zero, Set.ncard_eq_zero hf]
  constructor
  · intro h' i
    exact le_of_not_gt (fun hi => (show i ∈ above X x ω from hi) |> fun e => by rw [h'] at e; exact e)
  · intro h'
    ext i
    simp [above, not_lt_of_ge (h' i)]

theorem second (hx : 0 < x) :
    μ.real {ω | statistic X 1 ω ≤ x} =
      (∏' j, (1 - q x j)) * (1 + ∑' j, q x j / (1 - q x j)) := by
  rw [← second_cdf h hx]
  apply measureReal_congr
  filter_upwards [rank_event h hx 1, finite_above h hx] with ω he hf
  rw [he]
  apply propext
  change (above X x ω).Finite ∧ (above X x ω).ncard < 1+1 ↔
    ∀ i j, x < X i ω → x < X j ω → i = j
  rw [and_iff_right hf, Nat.lt_succ_iff, Set.ncard_le_one_iff hf]
  exact ⟨fun h' _ _ hi hj => h' hi hj, fun h' {_ _} hi hj => h' _ _ hi hj⟩

end Window.OrderStatistics
