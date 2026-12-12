import Window.Local

/-! Exact separation of the full geometric weight into the finite prefix
and the remaining random weight, using the almost-sure finite support. -/
noncomputable section
open Filter MeasureTheory Real
open scoped Topology
namespace Window.Local
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : ℕ → Ω → ℝ}

theorem weight_split (hE : RankWeak.UnitRows μ E) {n : ℕ} (hn : 0 < n) :
    ∀ᵐ ω ∂μ, weight E n 0 ω =
      weight E n (RankTransfer.J n) ω + (frontSum E n ω : ℝ) := by
  filter_upwards [Conditioning.finite_rows hE.scaled (Model.t_pos hn)] with ω hω
  let J := RankTransfer.J n
  let f := fun i : ℕ => ((i+1:ℕ) : ℝ) * rows E n i ω
  have ha : Summable (fun i => if i < J then (0:ℝ) else f i) := by
    refine summable_of_ne_finset_zero (s := hω.toFinset) ?_
    intro i hi
    have h : rows E n i ω = 0 := by
      by_contra he
      exact hi (hω.mem_toFinset.mpr he)
    simp [h,f]
  have hb : ∀ i ∉ Finset.range J, (if i < J then f i else (0:ℝ)) = 0 :=
    fun i hi => if_neg (fun e => hi (Finset.mem_range.mpr e))
  have hs : (∑' i, if i < J then f i else 0) = (frontSum E n ω : ℝ) := by
    rw [tsum_eq_sum hb, frontSum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [if_pos (Finset.mem_range.mp hi), Nat.cast_mul]
  rw [← hs]
  change _ = (∑' i, if i < J then 0 else f i) + _
  rw [← ha.tsum_add (summable_of_ne_finset_zero hb)]
  unfold weight
  refine tsum_congr fun i => ?_
  simp only [Nat.not_lt_zero, ↓reduceIte]
  unfold f
  split <;> simp

end Window.Local
