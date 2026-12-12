import Window.DeletionCost

/-!
Complex specialization of the deletion comparison, with the exact power,
cutoffs and normalization used by the analytic process in the paper.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace Window.Deletion
open Window.Estimates Window.Model Window.Localization

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : ℕ → Ω → ℝ} {n : ℕ}

def K (n : ℕ) := ⌊1 / eps n⌋₊

def rowWeight (n : ℕ) (z : ℂ) (m : ℕ) :=
  if m ∈ Finset.Icc 1 n then (m:ℂ)^exponent n z else 0

/-- The first K rows with repetitions. Each positive bin is truncated at n. -/
def rowSum (E : ℕ → Ω → ℝ) (n : ℕ) (z : ℂ) (ω : Ω) :=
  ∑ j ∈ Finset.range (K n), rowWeight n z (Local.rows E n j ω)

def centeredRows (μ : Measure Ω) (E : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (z : ℂ) :=
  (Real.sqrt (t n / H n) : ℂ) * (rowSum E n z ω - ∫ η, rowSum E n z η ∂μ)

def diff (E : ℕ → Ω → ℝ) (n : ℕ) (z : ℂ) (ω : Ω) :=
  distinctSum n E z ω - rowSum E n z ω

theorem cutoff_le (hn : 0 < n) (hh : 1 ≤ H n) : K n ≤ RankTransfer.J n := by
  have hp : 0 < eps n := Real.sqrt_pos.mpr (t_pos hn)
  apply Nat.cast_le (α := ℝ) |>.mp
  exact (Nat.floor_le (by positivity : 0 ≤ 1 / eps n)).trans
    ((div_le_div_of_nonneg_right (one_le_pow₀ hh) hp.le).trans (Nat.le_ceil _))

omit [MeasurableSpace Ω] in
theorem diff_apply (E : ℕ → Ω → ℝ) (n : ℕ) (z : ℂ) (ω : Ω) (L : ℂ →L[ℝ] ℝ) :
    L (diff E n z ω) =
      discrepancy (Local.rows E n) (K n) (RankTransfer.J n) (Finset.Icc 1 n)
        (fun m => L ((m:ℂ)^exponent n z)) ω := by
  let M := Local.rows E n
  let A := Finset.Icc 1 n
  let w := fun m : ℕ => L ((m:ℂ)^exponent n z)
  have he (m) :
      L ((Occupancy.hit M (RankTransfer.J n) m).indicator
        (fun _ => (m:ℂ)^exponent n z) ω) = w m * (1 - miss M (RankTransfer.J n) m ω) := by
    simp only [Set.indicator_apply, Occupancy.hit_iff, miss, w]
    split <;> simp
  have hr (j : ℕ) :
      L (rowWeight n z (M j ω)) = ∑ m ∈ A, w m * hit M j m ω := by
    simp only [hit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    unfold rowWeight A w
    split <;> simp
  rw [diff, Occupancy.distinctSum_eq, Occupancy.weightedC, rowSum, map_sub, map_sum, map_sum]
  change (∑ m ∈ A, L ((Occupancy.hit M (RankTransfer.J n) m).indicator
    (fun _ => (m:ℂ)^exponent n z) ω)) - (∑ j ∈ Finset.range (K n), L (rowWeight n z (M j ω))) =
    discrepancy M (K n) (RankTransfer.J n) A w ω
  simp_rw [he, hr]
  rw [Finset.sum_comm (s := Finset.range (K n)), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ => by rw [mul_sub (w m) (1 - _), Finset.mul_sum]

theorem rowSum_L2 (hE : RankWeak.UnitRows μ E) (n : ℕ) (z : ℂ) :
    MemLp (rowSum E n z) 2 μ := by
  unfold rowSum
  refine memLp_finset_sum _ (fun j _ => ?_)
  have hm : Measurable (fun ω => rowWeight n z (Local.rows E n j ω)) :=
    (measurable_of_countable (rowWeight n z)).comp
      (Conditioning.row_measurable hE.scaled _ j)
  refine MemLp.of_bound hm.aestronglyMeasurable
    (∑ m ∈ Finset.Icc 1 n, ‖(m:ℂ)^exponent n z‖) (Eventually.of_forall fun ω => ?_)
  unfold rowWeight
  split
  · rename_i hj
    exact Finset.single_le_sum (f := fun m : ℕ => ‖(m:ℂ)^exponent n z‖)
      (fun _ _ => norm_nonneg _) hj
  · rw [norm_zero]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem diff_L2 (hE : RankWeak.UnitRows μ E) (hn : 0 < n) (z : ℂ) :
    MemLp (diff E n z) 2 μ :=
  (Occupancy.distinctSum_L2 hE hn z).sub (rowSum_L2 hE n z)

private def component (E : ℕ → Ω → ℝ) (n : ℕ) (z : ℂ) (L : ℂ →L[ℝ] ℝ) :=
  discrepancy (Local.rows E n) (K n) (RankTransfer.J n) (Finset.Icc 1 n)
    (fun m => L ((m:ℂ)^exponent n z))

private theorem component_square (hE : RankWeak.UnitRows μ E) (hn : 0 < n)
    (hh : 1 ≤ H n) (z : ℂ) (L : ℂ →L[ℝ] ℝ) :
    Integrable (fun ω =>
      (component E n z L ω - ∫ η, component E n z L η ∂μ)^2) μ ∧
    (∫ ω, (component E n z L ω - ∫ η, component E n z L η ∂μ)^2 ∂μ) ≤
      ∑ m ∈ Finset.Icc 1 n, L ((m:ℂ)^exponent n z)^2 *
        cost (t n) (K n) (RankTransfer.J n) m := by
  have hgeom : GeometricRows μ (Local.rows E n) (t n) :=
    rows_of_exponentials hE.scaled (t_pos hn)
  have hK := cutoff_le hn hh
  refine ⟨?_, centered_square hgeom hK _ _⟩
  unfold component
  simp_rw [discrepancy_mean hgeom hK, ← centered_decomposition _ (t n) hK]
  exact (mart_past _ (weighted_past _ _ _ _ _ _) _).sq.int hgeom

private theorem complex_norm (v : ℂ) :
    ‖v‖^2 = (Complex.reCLM v)^2 + (Complex.imCLM v)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]
  rfl

private theorem diff_square (hE : RankWeak.UnitRows μ E) (hn : 0 < n)
    (hh : 1 ≤ H n) (z : ℂ) :
    (∫ ω, ‖diff E n z ω - ∫ η, diff E n z η ∂μ‖^2 ∂μ) ≤
      ∑ m ∈ Finset.Icc 1 n, ‖(m:ℂ)^exponent n z‖^2 * cost (t n) (K n) (RankTransfer.J n) m := by
  have hi := (diff_L2 hE hn z).integrable one_le_two
  have he (L : ℂ →L[ℝ] ℝ) (ω : Ω) :
      L (diff E n z ω - ∫ η, diff E n z η ∂μ) =
        component E n z L ω - ∫ η, component E n z L η ∂μ := by
    rw [map_sub, ← L.integral_comp_comm hi]
    simp only [diff_apply, component]
  obtain ⟨hr,hr'⟩ := component_square hE hn hh z Complex.reCLM
  obtain ⟨hi,hi'⟩ := component_square hE hn hh z Complex.imCLM
  simp only [complex_norm, he, add_mul, Finset.sum_add_distrib]
  rw [integral_add hr hi]
  exact add_le_add hr' hi'

theorem distinct_minus_rows (hE : RankWeak.UnitRows μ E) (hn : 2 ≤ n)
    (hh : 1 ≤ H n) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    (∫ ω, ‖diff E n z ω - ∫ η, diff E n z η ∂μ‖^2 ∂μ) ≤
      Real.exp (8*R) * (16 / t n) := by
  have hn' : 0 < n := by omega
  have ht := t_pos hn'
  obtain ⟨hk,hu,hl⟩ := row_cutoff ht (t_lt_one hn).le
  refine (diff_square hE hn' hh z).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (cost_sum ht hk hu hl (RankTransfer.J n) (Finset.Icc 1 n)) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Occupancy.power_bound hh hz hm) (cost_nonneg ht _ _ _)

/-- The first approximation of §2. The estimate holds simultaneously
    for all parameters on the given closed disk. -/
theorem normalized (hE : RankWeak.UnitRows μ E) (hn : 2 ≤ n)
    (hh : 1 ≤ H n) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    Integrable (fun ω => ‖F μ E n ω z - centeredRows μ E n ω z‖^2) μ ∧
    (∫ ω, ‖F μ E n ω z - centeredRows μ E n ω z‖^2 ∂μ) ≤
      (16 * Real.exp (8 * R)) / H n := by
  have hn' : 0 < n := by omega
  have ht := t_pos hn'
  have hH := H_pos hn
  have he (ω : Ω) : F μ E n ω z - centeredRows μ E n ω z =
      (Real.sqrt (t n / H n) : ℂ) * (diff E n z ω - ∫ η, diff E n z η ∂μ) := by
    unfold F centeredRows diff
    rw [integral_sub ((Occupancy.distinctSum_L2 hE hn' z).integrable one_le_two)
      ((rowSum_L2 hE n z).integrable one_le_two)]
    ring
  simp_rw [he,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (div_nonneg ht.le hH.le)]
  constructor
  · have hi := (diff_L2 hE hn' z).sub (memLp_const (μ := μ) (∫ η, diff E n z η ∂μ))
    exact ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi).const_mul _
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (distinct_minus_rows hE hn hh hz)
      (div_nonneg ht.le hH.le)).trans_eq ?_
    field_simp
    ring

theorem uniform_disk (hE : RankWeak.UnitRows μ E) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ R →
      Integrable (fun ω => ‖F μ E n ω z - centeredRows μ E n ω z‖^2) μ ∧
      (∫ ω, ‖F μ E n ω z - centeredRows μ E n ω z‖^2 ∂μ) ≤
        (16 * Real.exp (8 * R)) / H n := by
  filter_upwards [eventually_ge_atTop 2, Kernel.tendsto_H.eventually
    (eventually_ge_atTop 1)] with n hn hh
  exact fun _ hz => normalized hE hn hh hz

end Window.Deletion
