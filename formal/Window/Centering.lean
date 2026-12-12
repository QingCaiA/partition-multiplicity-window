import Window.PartitionMoments

/-! Exact centering transfer via the likelihood in L². -/
noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology Classical
namespace Window.Observable
open UnitModel Model Estimates RankWeak BinTransfer

def projected (n : ℕ) (z : ℂ) (ω : ℕ → ℝ) := (F μ E n ω z).re

theorem projected_meas (n : ℕ) (z : ℂ) : Measurable (projected n z) := by
  have he : projected n z = fun ω => (obs n z (prefixBins E n ω)).re := by
    funext ω; rw [obs_at_prefix]; rfl
  rw [he]
  exact prefix_meas unit_rows n fun S => (obs n z S).re

theorem projected_mean {n : ℕ} (hn : 0 < n) (z : ℂ) :
    (∫ ω, projected n z ω ∂μ) = 0 := by
  let b := ∫ w, distinctSum n E z w ∂μ
  have hi := (Occupancy.distinctSum_L2 unit_rows hn z).integrable one_le_two
  have hs : Integrable (fun ω => F μ E n ω z) μ :=
    (hi.sub (integrable_const b)).const_mul _
  change (∫ ω, RCLike.re (F μ E n ω z) ∂μ) = 0
  rw [integral_re hs]
  simp only [F, integral_const_mul, integral_sub hi (integrable_const _), integral_const,
    measureReal_univ_eq_one, one_smul, sub_self, mul_zero, map_zero]

theorem projected_L2 {n : ℕ} (hn : 0 < n) (hh : 1 ≤ H n) (z : ℂ) :
    MemLp (projected n z) 2 μ ∧
      (∫ ω, projected n z ω ^ 2 ∂μ) ≤ 10 * exp (8*‖z‖) := by
  obtain ⟨_,hi,hb⟩ := Occupancy.prefix_bound unit_rows hn hh (le_refl ‖z‖)
  have hs (ω : ℕ → ℝ) : projected n z ω ^ 2 ≤ ‖F μ E n ω z‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  have ha := (projected_meas n z).aestronglyMeasurable (μ := μ)
  have hu : Integrable (fun ω => projected n z ω ^ 2) μ := by
    refine hi.mono' (ha.pow 2) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hs ω
  exact ⟨(memLp_two_iff_integrable_sq ha).mpr hu, (integral_mono hu hi hs).trans hb⟩

theorem mean_difference (z : ℂ) :
    Tendsto (fun n => (avgObs n z).re) atTop (𝓝 0) := by
  have h₂ : ∀ᶠ n in atTop, MemLp (projected n z) 2 μ ∧
      (∫ ω, projected n z ω ^ 2 ∂μ) ≤ 10 * exp (8*‖z‖) := by
    filter_upwards [eventually_gt_atTop 0,
      Kernel.tendsto_H.eventually (eventually_ge_atTop 1)] with n hn hh
    exact projected_L2 hn hh z
  have hl := Likelihood.change_of_mean Transfer.likelihood_L2.1 Transfer.likelihood_L2.2
    (h₂.mono fun _ h => h.1) (h₂.mono fun _ h => h.2)
  have hw : Tendsto (fun n => ∫ ω, Local.ratio μ E n ω * projected n z ω ∂μ) atTop (𝓝 0) := by
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [projected_mean hn z, sub_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n => (∫ ω, Local.ratio μ E n ω * projected n z ω ∂μ) -
        allowance 4 (bound ‖z‖) n) atTop (𝓝 0) by simpa using hw.sub (allowance_zero 4 (bound ‖z‖)))
    (show Tendsto (fun n => (∫ ω, Local.ratio μ E n ω * projected n z ω ∂μ) +
        allowance 4 (bound ‖z‖) n) atTop (𝓝 0) by simpa using hw.add (allowance_zero 4 (bound ‖z‖))) ?_ ?_
  all_goals
    filter_upwards [transfer_error 4 (bound ‖z‖), eventually_ge_atTop (2:ℕ),
      Kernel.tendsto_H.eventually (eventually_ge_atTop 1)] with n he hn hh
    have h := he (fun S => (obs n z S).re) (fun S =>
      (Complex.abs_re_le_norm _).trans (obs_bound hn hh (le_refl ‖z‖) S))
      (Complex.continuous_re.measurable.comp (measurable_bins n z))
    simp_rw [obs_at_prefix] at h
    have hr : (avgObs n z).re = average n (fun S => (obs n z S).re) := by
      rw [avgObs, ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum]
      rfl
    rw [hr]
    unfold projected
    linarith [(abs_le.mp h).1,(abs_le.mp h).2]

end Window.Observable
