import Window.Samples

/-! From the real projections of the independent mode sum to the exact
finite partition laws. Only the indicated pointwise approximation is used. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Classical
namespace Window.Samples
open UnitModel Model Estimates Observable Fourier
variable {d : ℕ}

def approximation : Prop :=
  ∀ x : ℝ, (∀ᶠ n in atTop, Integrable (fun ω =>
    ‖F μ E n ω x - P E n ω x‖) μ) ∧
    Tendsto (fun n => ∫ ω, ‖F μ E n ω x - P E n ω x‖ ∂μ) atTop (𝓝 0)

theorem P_meas (n : ℕ) (z : ℂ) : Measurable (fun ω => P E n ω z) := by
  unfold P
  refine Measurable.const_mul ?_ _
  apply Finset.measurable_sum
  intro i _
  exact (Complex.continuous_ofReal.measurable.comp
    ((measurable_pi_apply i).sqrt.sub_const _)).const_mul _

def modeChar (x c : Fin d → ℝ) (n : ℕ) :=
  ∫ ω, wave (∑ i, c i * (P E n ω (x i:ℂ)).re) ∂μ

theorem mode_error (x c : Fin d → ℝ) (ha : approximation) :
    Tendsto (fun n => dist (modeChar x c n) (prefixChar x c n)) atTop (𝓝 0) := by
  let err (i : Fin d) (n : ℕ) (ω : ℕ → ℝ) :=
    2 * ‖c i‖ * ‖F μ E n ω (x i) - P E n ω (x i)‖
  have he (i : Fin d) : Tendsto (fun n => ∫ ω, err i n ω ∂μ) atTop (𝓝 0) := by
    simp only [err, integral_const_mul]
    simpa only [mul_zero] using (ha (x i)).2.const_mul (2 * ‖c i‖)
  have hb : Tendsto (fun n => ∑ i, ∫ ω, err i n ω ∂μ) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ (fun i _ => he i)
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hb
  have hi : ∀ᶠ n in atTop, ∀ i, Integrable (err i n) μ :=
    eventually_all.mpr fun i => (ha (x i)).1.mono fun n h => h.const_mul _
  filter_upwards [hi] with n hn
  let f := fun ω => ∑ i, c i * projected n (x i) ω
  let g := fun ω => ∑ i, c i * (P E n ω (x i:ℂ)).re
  have hfm : Measurable f := Finset.measurable_sum _ fun i _ =>
    (projected_meas _ _).const_mul _
  have hgm : Measurable g := Finset.measurable_sum _ fun i _ =>
    (Complex.continuous_re.measurable.comp (P_meas _ _)).const_mul _
  have hi' (y : (ℕ → ℝ) → ℝ) (hy : Measurable y) :
      Integrable (fun ω => wave (y ω)) μ :=
    (integrable_const (1:ℝ)).mono' (wave_continuous.measurable.comp hy).aestronglyMeasurable
      (Eventually.of_forall fun ω => (wave_norm _).le)
  change dist (∫ ω, wave (g ω) ∂μ) (∫ ω, wave (f ω) ∂μ) ≤ _
  rw [dist_comm, dist_eq_norm, ← integral_sub (hi' f hfm) (hi' g hgm),
    ← integral_finset_sum Finset.univ (fun i _ => hn i)]
  refine norm_integral_le_of_norm_le
    (integrable_finset_sum _ (fun i _ => hn i)) (Eventually.of_forall fun ω => ?_)
  refine (wave_lipschitz (f ω) (g ω)).trans ?_
  unfold f g
  rw [← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub, norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    rw [projected, ← Complex.sub_re]
    exact Complex.abs_re_le_norm _) (by positivity)

variable {S : Type} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
  {W : S → C(ℝ,ℝ)} {G : S → Derivatives.Entire}

theorem finite_char (hG : Targets.IntegralVersion ν W G) (ha : approximation)
    (x c : Fin d → ℝ) :
    Tendsto (actual x c) atTop
      (𝓝 (∫ ω, wave (∑ i, c i * Derivatives.realTrace (G ω) (x i)) ∂ν)) := by
  have hp := (LimitGaussian.modes_to_integral hG x c).congr_dist (mode_error x c ha)
  obtain ⟨h₀, h₁⟩ := recenter x c
  have hw := hp.mul h₀
  rw [mul_one] at hw
  have ht := hw.congr (fun n => (h₁ n).symm)
  simpa only [sub_add_cancel, zero_add] using (bin_transfer x c).add ht

theorem sample_laws (hG : Targets.IntegralVersion ν W G) (ha : approximation) :
    Upgrade.RealSamples ν G :=
  PartitionTests.partition_tests hG partition_second (fun _ _ => finite_char hG ha _ _)

theorem process_limit (hG : Targets.IntegralVersion ν W G) (ha : approximation) :
    Targets.EntireLimit ∧ Targets.SmoothLimit :=
  let ht := Upgrade.entire_of_realSamples hG (sample_laws hG ha) partition_second
  ⟨ht,Targets.smooth_of_entire ht⟩

end Window.Samples
