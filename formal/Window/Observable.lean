import Window.Transfer
import Window.Occupancy

/-! Occupied-set tests. Keep the same prefix centering on both sides. -/
noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology Classical
namespace Window.Observable
open UnitModel Model Estimates RankWeak BinTransfer

def raw (n : ℕ) (z : ℂ) (S : Set ℕ) :=
  ∑ m ∈ Finset.Icc 1 n, if m ∈ S then (m:ℂ) ^ exponent n z else 0

def obs (n : ℕ) (z : ℂ) (S : Set ℕ) :=
  (√(t n / H n) : ℂ) * (raw n z S - ∫ ω, distinctSum n E z ω ∂μ)

def bound (R : ℝ) := 2 * exp (8*R) * (Real.pi ^ 2 / 6)^2

theorem raw_at_partition {n : ℕ} (q : Nat.Partition n) (z : ℂ) :
    raw n z (occupied q) = D q (exponent n z) := by
  unfold raw D
  let f : ℕ → ℂ := fun m => if m ∈ occupied q then (m:ℂ)^exponent n z else 0
  calc
    _ = ∑ m ∈ Finset.Icc 1 n, f m := by
      apply Finset.sum_congr rfl
      intro m hm
      by_cases h : m ∈ occupied q <;> simp [f, h]
    _ = ∑ m ∈ occupied q, f m := by
      symm
      exact Finset.sum_subset (fun m hm => Finset.mem_Icc.mpr ⟨occupied_pos hm, occupied_bound hm⟩)
        (fun m _ hm => if_neg hm)
    _ = _ := Finset.sum_congr rfl (fun m hm => if_pos hm)

theorem raw_at_prefix (n : ℕ) (z : ℂ) (ω : ℕ → ℝ) :
    raw n z (prefixBins E n ω) = distinctSum n E z ω := by
  unfold raw distinctSum
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, Estimates.bins, Finset.mem_erase,
    Finset.mem_image, Finset.mem_range, prefixBins, Localization.firstValues, mem_setOf_eq,
    Local.rows, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  tauto

theorem obs_at_prefix (n : ℕ) (z : ℂ) (ω : ℕ → ℝ) :
    obs n z (prefixBins E n ω) = F μ E n ω z := by rw [obs, raw_at_prefix, F]

theorem measurable_bins (n : ℕ) (z : ℂ) :
    Measurable (fun ω => obs n z (RankWeak.bins E n ω)) := by
  have hm (m : ℕ) : MeasurableSet {ω | m ∈ RankWeak.bins E n ω} := by
    have he : {ω | m ∈ RankWeak.bins E n ω} =
        {ω : ℕ → ℝ | 0 < m} ∩ ⋃ j : ℕ, Local.rows E n j ⁻¹' {m} := by
      ext ω
      simp [RankWeak.bins, Localization.values, Local.rows]
    rw [he]
    have hs : MeasurableSet {ω : ℕ → ℝ | 0 < m} := by by_cases h : 0 < m <;> simp [h]
    exact hs.inter (MeasurableSet.iUnion fun j =>
      (Conditioning.row_measurable unit_rows.scaled _ j) (measurableSet_singleton _))
  have hraw : Measurable (fun ω => raw n z (RankWeak.bins E n ω)) :=
    Finset.measurable_sum _ fun m _ => Measurable.ite (hm m) measurable_const measurable_const
  exact (hraw.sub measurable_const).const_mul _

theorem raw_bound {n : ℕ} (hn : 1 ≤ H n) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) (S : Set ℕ) :
    ‖raw n z S‖ ≤ exp (8*R) * (n:ℝ)^2 := by
  have hR := (norm_nonneg z).trans hz
  unfold raw
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _m ∈ Finset.Icc 1 n, exp (8*R)*(n:ℝ) := by
      refine Finset.sum_le_sum fun m hm => ?_
      split
      · have he := Occupancy.power_bound hn hz hm
        have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
        have h2 : (m:ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hm).2
        have ha : 1 ≤ exp (8*R) := Real.one_le_exp_iff.mpr (by positivity)
        have hb := one_le_mul_of_one_le_of_one_le ha h1
        apply le_trans _ (mul_le_mul_of_nonneg_left h2 (exp_pos _).le)
        nlinarith
      · rw [norm_zero]
        positivity
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; simp; ring

theorem obs_bound {n : ℕ} (hn : 2 ≤ n) (hh : 1 ≤ H n) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R)
    (S : Set ℕ) : ‖obs n z S‖ ≤ bound R / (t n)^4 := by
  have ht := t_pos (by omega : 0 < n)
  have hs : √(t n / H n) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one (by linarith : 0 < H n)).mpr ((t_lt_one hn).le.trans hh))
  have hu : ‖∫ ω, distinctSum n E z ω ∂μ‖ ≤ exp (8*R) * (n:ℝ)^2 := by
    have hb (ω : ℕ → ℝ) : ‖distinctSum n E z ω‖ ≤ exp (8*R) * (n:ℝ)^2 := by
      rw [← raw_at_prefix]; exact raw_bound hh hz _
    simpa using norm_integral_le_of_norm_le (μ := μ)
      (integrable_const (exp (8*R) * (n:ℝ)^2)) (f := distinctSum n E z) (Eventually.of_forall hb)
  rw [obs, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) hs).trans ((norm_sub_le _ _).trans
    ((add_le_add (raw_bound hh hz _) hu).trans_eq ?_))
  unfold bound
  rw [← SizeLower.scale_identity (by omega : 0 < n)]
  field_simp
  ring

end Window.Observable
