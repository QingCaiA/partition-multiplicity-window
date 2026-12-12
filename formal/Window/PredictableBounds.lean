import Window.PredictableBase

/-!
Uniform pathwise estimates for compactly supported occupancy tests. The
product of future miss probabilities makes the sum of all row variance
bounds telescope separately in each bin.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology Classical
namespace Window.Predictable
open Window.Localization Window.Deletion Window.Model
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : ℕ → Ω → ℝ} {n : ℕ}

theorem test_bounds (f : Vague.Test) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧
      (∀ x, |Vague.extendZero f x| ≤ C) ∧
      (∀ x, b < x → Vague.extendZero f x = 0) := by
  have hc : IsCompact (tsupport (f : Vague.Ray → ℝ)) := f.hasCompactSupport
  obtain ⟨B,hB⟩ := (hc.image (continuous_subtype_val : Continuous
    (fun x : Vague.Ray => x.val))).bddAbove
  obtain ⟨d,hd⟩ := hc.exists_bound_of_continuousOn (map_continuous f).continuousOn
  refine ⟨|B|+1, |d|+1, by positivity, by positivity, ?_, ?_⟩
  · intro x
    unfold Vague.extendZero
    split
    · rename_i hx
      let y : Vague.Ray := ⟨x,hx⟩
      by_cases hy : y ∈ tsupport (f : Vague.Ray → ℝ)
      · exact (hd y hy).trans ((le_abs_self d).trans (by linarith))
      · change |f y| ≤ _
        rw [image_eq_zero_of_nmem_tsupport hy, abs_zero]
        positivity
    · simp; positivity
  · intro x hx
    unfold Vague.extendZero
    split
    · rename_i hp
      apply image_eq_zero_of_nmem_tsupport
      intro hy
      have hh : x ≤ B := hB ⟨⟨x,hp⟩,hy,rfl⟩
      linarith [le_abs_self B]
    · rfl

theorem weight_sum {b C : ℝ} (hb : 0 < b)
    (f : Vague.Test) (hC : ∀ x, |Vague.extendZero f x| ≤ C)
    (hs : ∀ x, b < x → Vague.extendZero f x = 0) (hn : 0 < n) :
    (∑ m ∈ Finset.Icc 1 n, (weights n f m)^2) ≤ b * C^2 := by
  let I := (Finset.Icc 1 n).filter (fun m : ℕ => eps n * m ≤ b)
  have he : 0 < eps n := Real.sqrt_pos.mpr (t_pos hn)
  have hc : eps n * (I.card : ℝ) ≤ b := by
    have hsub : I ⊆ Finset.Icc 1 ⌊b / eps n⌋₊ := by
      intro i hi
      obtain ⟨hi1,hi2⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi1).1,
        (Nat.le_floor_iff (by positivity)).mpr ((le_div_iff₀' he).mpr hi2)⟩
    have hle : I.card ≤ ⌊b / eps n⌋₊ := by
      simpa using Finset.card_le_card hsub
    exact (le_div_iff₀' he).mp ((Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity)))
  calc
    _ = ∑ m ∈ I, (weights n f m)^2 := by
      refine (Finset.sum_filter_of_ne ?_).symm
      intro m _ hm
      exact le_of_not_gt fun hg => hm (by simp [weights, hs _ hg])
    _ ≤ ∑ _m ∈ I, eps n * C^2 := by
      refine Finset.sum_le_sum fun m _ => ?_
      rw [weights, mul_pow, Real.sq_sqrt he.le]
      refine mul_le_mul_of_nonneg_left ?_ he.le
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hC (eps n*m)) 2
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,mul_comm (I.card : ℝ)]
      exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

def V (E : ℕ → Ω → ℝ) (n : ℕ) (f : Vague.Test) :=
  total (Local.rows E n) (t n) (Finset.Icc 1 n) (coeffs E n f) (RankTransfer.J n)

theorem bounds (hE : RankWeak.UnitRows μ E) (f : Vague.Test) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop,
      (∀ ω, V E n f ω ≤ B) ∧
      (∀ j < RankTransfer.J n, ∀ ω,
        |jump (Local.rows E n) (t n) j (Finset.Icc 1 n) (coeffs E n f j) ω| ≤
          B * Real.sqrt (eps n)) ∧
      (∀ j < RankTransfer.J n, ∀ ω,
        rowVar (Local.rows E n) (t n) (Finset.Icc 1 n) (coeffs E n f) j ω ≤
          (B * Real.sqrt (eps n))^2) := by
  obtain ⟨b,C,hb,hc,hC,hs⟩ := test_bounds f
  let B := b*C^2 + 2*C
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hgeom : GeometricRows μ (Local.rows E n) (t n) :=
    rows_of_exponentials hE.scaled (t_pos hn)
  have hbw : ∀ j m, ∀ ω, |coeffs E n f j m ω| ≤ Real.sqrt (eps n) * C := by
    intro j m ω
    refine (abs_weight hgeom (RankTransfer.J n) j m (weights n f) ω).trans ?_
    rw [weights, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hC _) (Real.sqrt_nonneg _)
  have hbc : 2*C ≤ B := le_add_of_nonneg_left (by positivity)
  refine ⟨fun ω => ?_, fun j _ ω => ?_, fun j _ ω => ?_⟩
  · refine (total_upper hgeom _ _ (weights n f) ω).trans ?_
    exact (weight_sum hb f hC hs hn).trans (le_add_of_nonneg_right (by positivity))
  · refine (jump_abs hgeom (A := coeffs E n f) (s := Finset.Icc 1 n)
      (by positivity : 0 ≤ Real.sqrt (eps n) * C) (fun m _ => hbw j m) ω).trans ?_
    rw [mul_comm (Real.sqrt _),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbc (Real.sqrt_nonneg _)
  · refine rowVar_upper hgeom (by positivity) ?_ ω
    intro m _ w
    rw [mul_comm B]
    exact (hbw j m w).trans (mul_le_mul_of_nonneg_left
      (le_trans (by linarith : C ≤ 2*C) hbc) (Real.sqrt_nonneg _))

end Window.Predictable
