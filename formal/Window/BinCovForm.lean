import Window.BinCov
import Window.Predictable
import Window.UnitModel

/-! Predictable variances, polarization and positivity of the limiting kernel. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal Classical
namespace Window.BinCov
open Window.Model Window.Localization Window.Occupancy

open Window.Vague Window.UnitModel ProbabilityTheory

theorem form_symm (f g : Test) (n : ℕ) :
    form μ E f g n = form μ E g f n := by
  unfold form
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
  rw [entry,entry,inter_comm]
  ring

theorem kernel_symm (f g : Test) : Targets.kernel f g = Targets.kernel g f :=
  tendsto_nhds_unique ((covariance_limit unit_rows f g).congr (form_symm f g))
    (covariance_limit unit_rows g f)

theorem disc_eq (n : ℕ) (f : Test) (ω : ℕ → ℝ) :
    Deletion.discrepancy (Local.rows E n) 0 (RankTransfer.J n) (Finset.Icc 1 n)
      (Predictable.weights n f) ω =
    weighted (Local.rows E n) (RankTransfer.J n) (Finset.Icc 1 n)
      (Predictable.weights n f) ω := by
  unfold Deletion.discrepancy weighted
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Finset.range_zero,Finset.sum_empty,sub_zero,Deletion.miss,
    Set.indicator_apply,hit_iff]
  split <;> simp

theorem expected_form {n : ℕ} (hn : 0 < n) (f : Test) :
    (∫ ω, Predictable.V E n f ω ∂μ) = form μ E f f n := by
  let M := Local.rows E n
  let J := RankTransfer.J n
  let s := Finset.Icc 1 n
  let w := Predictable.weights n f
  have hh : GeometricRows μ M (t n) := rows_of_exponentials unit_rows.scaled (t_pos hn)
  have ha := Deletion.weighted_past M (t n) 0 J s w
  have hd := Deletion.discrepancy_mean hh (Nat.zero_le J) s w
  have he : (∫ ω, weighted M J s w ω ∂μ) = Deletion.expected (t n) 0 J s w := by
    exact (integral_congr_ae (Eventually.of_forall fun ω => (disc_eq n f ω).symm)).trans hd
  have hi := weighted_L2 hh J s w
  let A := Deletion.weighted M (t n) 0 J w
  have heq (ω) : Deletion.mart M (t n) s A J ω =
      weighted M J s w ω - ∫ ξ, weighted M J s w ξ ∂μ := by
    rw [he]
    exact (Deletion.centered_decomposition _ _ (Nat.zero_le J) s w ω).trans
      (congrArg (· - Deletion.expected (t n) 0 J s w) (disc_eq n f ω))
  change (∫ ω, Predictable.total M (t n) s A J ω ∂μ) = _
  rw [Predictable.expected_total hh ha, variance_of_integral_eq_zero
    ((Deletion.mart_past _ ha J).meas hh).aemeasurable (Deletion.mart_mean hh ha J)]
  change (∫ ω, Deletion.mart M (t n) s A J ω ^ 2 ∂μ) = _
  simp_rw [heq]
  rw [← variance_eq_integral hi.aestronglyMeasurable.aemeasurable,
    weighted_variance hh, form, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  change w m * w l * entry μ E n m l = _
  unfold w Predictable.weights
  rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (eps_pos hn).le]
  ring

theorem expected_predictable (f : Test) :
    Tendsto (fun n => ∫ ω, Predictable.V E n f ω ∂μ) atTop (𝓝 (Targets.kernel f f)) :=
  (covariance_limit unit_rows f f).congr'
    ((eventually_gt_atTop (0:ℕ)).mono fun _ hn => (expected_form hn f).symm)

theorem kernel_nonneg (f : Test) : 0 ≤ Targets.kernel f f := by
  apply ge_of_tendsto (expected_predictable f)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hh : GeometricRows μ (Local.rows E n) (t n) :=
    rows_of_exponentials unit_rows.scaled (t_pos hn)
  unfold Predictable.V Predictable.coeffs
  rw [Predictable.expected_total hh (Deletion.weighted_past _ _ _ _ _ _)]
  exact ProbabilityTheory.variance_nonneg _ _

variable {d : ℕ}

theorem extend_lin (f : Fin d → Test) (c : Fin d → ℝ) (x : ℝ) :
    extendZero (∑ i, c i • f i) x = ∑ i, c i * extendZero (f i) x := by
  by_cases h : 0<x <;> simp [extendZero,h,CompactlySupportedContinuousMap.sum_apply,
    CompactlySupportedContinuousMap.smul_apply]

theorem U_lin {n : ℕ} (f : Fin d → Test) (c : Fin d → ℝ) (q : Nat.Partition n) :
    U (extendZero (∑ i, c i • f i)) q = ∑ i, c i * U (extendZero (f i)) q := by
  have hs (a : Nat.Partition n) :
      score (extendZero (∑ i, c i • f i)) a = ∑ i, c i * score (extendZero (f i)) a := by
    simp only [score,extend_lin,Finset.mul_sum]
    exact Finset.sum_comm
  simp only [U,hs]
  rw [Finset.sum_comm (s := Finset.univ (α := Nat.Partition n)),Finset.sum_div,
      ← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  ring

private theorem form_lin (f : Fin d → Test) (c : Fin d → ℝ) (g : Test) (n : ℕ) :
    form μ E (∑ i, c i • f i) g n = ∑ i, c i * form μ E (f i) g n := by
  unfold form
  simp_rw [extend_lin,Finset.sum_mul]
  have hu (m : ℕ) :
      (∑ l ∈ Finset.Icc 1 n, ∑ i, c i * extendZero (f i) (eps n*m) *
        extendZero g (eps n*l) * entry μ E n m l) =
      ∑ i, ∑ l ∈ Finset.Icc 1 n, c i * extendZero (f i) (eps n*m) *
        extendZero g (eps n*l) * entry μ E n m l := Finset.sum_comm
  simp_rw [hu]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun l _ => ?_
  ring

theorem kernel_left (f : Fin d → Test) (c : Fin d → ℝ) (g : Test) :
    Targets.kernel (∑ i, c i • f i) g = ∑ i, c i * Targets.kernel (f i) g := by
  refine tendsto_nhds_unique (covariance_limit unit_rows _ g) ?_
  simp_rw [show form μ E (∑ i, c i • f i) g =
    fun n => ∑ i, c i * form μ E (f i) g n from funext (form_lin f c g)]
  exact tendsto_finset_sum _ fun i _ => (covariance_limit unit_rows (f i) g).const_mul _

theorem kernel_lin (f : Fin d → Test) (c : Fin d → ℝ) :
    Targets.kernel (∑ i, c i • f i) (∑ i, c i • f i) =
      ∑ i, ∑ j, c i * c j * Targets.kernel (f i) (f j) := by
  rw [kernel_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [kernel_symm,kernel_left,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [kernel_symm, mul_assoc]

theorem kernel_psd (f : Fin d → Test) (c : Fin d → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * Targets.kernel (f i) (f j) := by
  rw [← kernel_lin]
  exact kernel_nonneg _

end Window.BinCov
