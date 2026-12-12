import Window.TestTransfer

/-! Uniform moment bounds on the genuine finite partition space. -/
noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology Classical Window.Derivatives
namespace Window.Observable
open UnitModel Model Estimates RankWeak BinTransfer

theorem second_bound (R : ℝ) :
    ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ R →
      average n (fun S => ‖obs n z S‖^2) ≤ 4 * (10 * exp (8*R)) + 1 := by
  filter_upwards [transfer_error 8 (bound R ^ 2), Transfer.ratio_bound,
    eventually_ge_atTop (2:ℕ), Kernel.tendsto_H.eventually (eventually_ge_atTop 1),
    (allowance_zero 8 (bound R ^ 2)).eventually (ge_mem_nhds zero_lt_one),
    Transfer.likelihood_L2.1] with n he hb hn hh ha hl
  intro z hz
  have ht := t_pos (show 0<n by omega)
  let f := fun S => ‖obs n z S‖^2
  have hf (S) : ‖f S‖ ≤ bound R ^ 2 / t n ^ 8 := by
    have hp := pow_le_pow_left₀ (norm_nonneg _) (obs_bound hn hh hz S) 2
    rw [div_pow, ← pow_mul] at hp
    rw [Real.norm_of_nonneg (show 0 ≤ f S from sq_nonneg _)]
    exact hp
  have e := he f hf ((measurable_bins n z).norm.pow_const _)
  obtain ⟨_,hi,hupper⟩ := Occupancy.prefix_bound unit_rows (by omega : 0 < n) hh hz
  have hf' (ω) : f (prefixBins E n ω) = ‖F μ E n ω z‖^2 := by exact congrArg (fun v : ℂ => ‖v‖^2) (obs_at_prefix n z ω)
  simp_rw [hf'] at e
  have hmeas : AEStronglyMeasurable (Local.ratio μ E n) μ := by
    have h := hl.aestronglyMeasurable.add_const (1:ℝ)
    simpa using h
  have hh' : Integrable (fun ω => Local.ratio μ E n ω * ‖F μ E n ω z‖^2) μ :=
    hi.bdd_mul hmeas ⟨4,fun ω => by rw [Real.norm_of_nonneg (hb ω).1]; exact (hb ω).2⟩
  have hh'' := integral_mono hh' (hi.const_mul 4)
    (fun ω => mul_le_mul_of_nonneg_right (hb ω).2 (sq_nonneg _))
  rw [integral_const_mul] at hh''
  change average n f ≤ _
  change allowance 8 (bound R ^ 2) n ≤ 1 at ha
  linarith [(abs_le.mp e).2]

def avgObs (n : ℕ) (z : ℂ) :=
  (∑ q : Nat.Partition n, obs n z (occupied q)) / Fintype.card (Nat.Partition n)

theorem centered_obs {n : ℕ} (q : Nat.Partition n) (z : ℂ) :
    X q z = obs n z (occupied q) - avgObs n z := by
  have h : (Fintype.card (Nat.Partition n) : ℂ) ≠ 0 :=
    by exact_mod_cast (Fintype.card_pos (α := Nat.Partition n)).ne'
  simp only [X, obs, avgObs, raw_at_partition, meanD, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem center_le (n : ℕ) (z : ℂ) :
    (∑ q : Nat.Partition n, ‖X q z‖^2) / Fintype.card (Nat.Partition n) ≤
      average n (fun S => ‖obs n z S‖^2) := by
  have he (q : Nat.Partition n) : obs n z (occupied q) = X q z + avgObs n z := by
    rw [centered_obs, sub_add_cancel]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp_rw [he, norm_add_sq_real]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner,
    sum_X_zero, inner_zero_left, mul_zero, add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The uniform bound on every integer circle for the actual partitions. -/
theorem partition_second : Upgrade.PartitionSecondMoments := by
  intro m
  let R : ℝ := m+1
  let g (n : ℕ) (z : ℂ) := (∑ q : Nat.Partition n, ‖X q z‖^2) / Fintype.card (Nat.Partition n)
  have hc (n : ℕ) : Continuous (g n) :=
    (continuous_finset_sum _ (fun q _ => ((entire_X q).continuous.norm.pow 2))).div_const _
  choose C hC using fun n => (isCompact_sphere (0:ℂ) R).exists_bound_of_continuousOn (hc n).continuousOn
  obtain ⟨N,hN⟩ := eventually_atTop.mp (second_bound R)
  obtain ⟨D,hD⟩ := ((Set.finite_lt_nat N).image C).bddAbove
  refine ⟨max D (4 * (10 * exp (8*R)) + 1), ?_⟩
  intro n z hz
  by_cases hn : n < N
  · exact le_trans (le_abs_self (g n z)) ((hC n z hz).trans
      ((hD (Set.mem_image_of_mem _ hn)).trans (le_max_left _ _)))
  have hz' : ‖z‖ ≤ R := by
    rw [Metric.mem_sphere,dist_zero_right] at hz
    exact hz.le
  exact (center_le n z).trans ((hN n (le_of_not_gt hn) z hz').trans (le_max_right _ _))

theorem tight : IsTightMeasureSet (Set.range (fun i => (Upgrade.partitionLaw i).toMeasure)) :=
  Upgrade.partition_tight partition_second

end Window.Observable
