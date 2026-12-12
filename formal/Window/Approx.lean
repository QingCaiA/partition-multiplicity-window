import Window.ApproxMoment

/-!
Combining the independent-row comparison with the centered deletion lemma.
This yields the complex pointwise estimate uniformly on every fixed disk.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
namespace Window.Approx
open Window.Model Window.Deletion Window.Estimates

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : ℕ → Ω → ℝ} {n : ℕ} {z : ℂ} {R : ℝ}

def bound (R : ℝ) := 2 * (16 * Real.exp (8*R) + 12 * constant R)

theorem bound_pos (R : ℝ) : 0 < bound R := by
  have h := constant_pos R
  unfold bound
  positivity

omit [IsProbabilityMeasure μ] in
theorem p_meas (hE : RankWeak.UnitRows μ E) (n : ℕ) (z : ℂ) :
    Measurable (fun ω => P E n ω z) := by
  unfold P
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro j _
  exact (Complex.continuous_ofReal.measurable.comp
    ((hE.meas j).sqrt.sub_const _)).const_mul _

private def mainTerm (E : ℕ → Ω → ℝ) (n j : ℕ) (z : ℂ) (ω : Ω) :=
  ((beta n j : ℂ) * phase n j z) * (Real.sqrt (E j ω) : ℂ)

private theorem mainInt (hE : RankWeak.UnitRows μ E) (n j : ℕ) (z : ℂ) :
    Integrable (mainTerm E n j z) μ :=
  ((sqrt_int hE j).ofReal (𝕜 := ℂ)).const_mul _

private theorem P_eq (hE : RankWeak.UnitRows μ E) (n : ℕ) (z : ℂ) (ω : Ω) :
    P E n ω z = (∑ j ∈ Finset.range (K n), mainTerm E n j z ω) -
      ∫ η, ∑ j ∈ Finset.range (K n), mainTerm E n j z η ∂μ := by
  rw [integral_finset_sum _ (fun j _ => mainInt hE n j z), ← Finset.sum_sub_distrib]
  unfold P
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold mainTerm
  rw [integral_const_mul, integral_complex_ofReal, sqrt_mean hE]
  unfold beta phase Modes.node
  push_cast
  ring

/-- The sum of centered independent deviations is exactly the difference
    of the row sum and the exponential modes. -/
theorem centered_identity (hE : RankWeak.UnitRows μ E) (hn : 2 ≤ n)
    (z : ℂ) (ω : Ω) :
    centeredRows μ E n ω z - P E n ω z =
      (∑ j ∈ Finset.range (K n), err E n z j ω) -
      ∫ η, ∑ j ∈ Finset.range (K n), err E n z j η ∂μ := by
  have hs (w : Ω) : (∑ j ∈ Finset.range (K n), err E n z j w) =
      (Real.sqrt (t n / H n):ℂ) * rowSum E n z w -
      ∑ j ∈ Finset.range (K n), mainTerm E n j z w := by
    rw [rowSum, Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j hj => err_eq E hn hj z w
  simp_rw [hs]
  rw [integral_sub (((rowSum_L2 hE n z).integrable one_le_two).const_mul _)
    (integrable_finset_sum _ (fun j _ => mainInt hE n j z)), integral_const_mul,
    P_eq hE n z, centeredRows]
  ring

theorem independent_error (hE : RankWeak.UnitRows μ E) (hn : 2 ≤ n)
    (hh : 1 ≤ H n) (hz : ‖z‖ ≤ R) :
    Integrable (fun ω => ‖centeredRows μ E n ω z - P E n ω z‖^2) μ ∧
    (∫ ω, ‖centeredRows μ E n ω z - P E n ω z‖^2 ∂μ) ≤ 12 * constant R / H n := by
  simp_rw [centered_identity hE hn]
  have hY := err_L2 hE hn hh z
  have hs : MemLp (fun ω => ∑ j ∈ Finset.range (K n), err E n z j ω) 2 μ :=
    memLp_finset_sum _ (fun j _ => hY j)
  have hZ := hs.sub (memLp_const (∫ η, ∑ j ∈ Finset.range (K n), err E n z j η ∂μ))
  exact ⟨(memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).mp hZ,
    (Moment.variance_bound (err_indep hE n z) hY _).trans (err_bound hE hn hh hz)⟩

omit [IsProbabilityMeasure μ] in
private theorem combine {A B D : Ω → ℂ}
    (ha : Integrable (fun ω => ‖A ω - B ω‖ ^ 2) μ)
    (hb : Integrable (fun ω => ‖B ω - D ω‖ ^ 2) μ)
    (hm : Measurable A) (hd : Measurable D) :
    Integrable (fun ω => ‖A ω - D ω‖ ^ 2) μ ∧
    (∫ ω, ‖A ω - D ω‖ ^ 2 ∂μ) ≤
      2 * ((∫ ω, ‖A ω - B ω‖ ^ 2 ∂μ) + ∫ ω, ‖B ω - D ω‖ ^ 2 ∂μ) := by
  have hi : Integrable (fun ω => 2 * (‖A ω-B ω‖^2 + ‖B ω-D ω‖^2)) μ :=
    (ha.add hb).const_mul _
  have hle (ω : Ω) : ‖A ω - D ω‖^2 ≤ 2 * (‖A ω-B ω‖^2 + ‖B ω-D ω‖^2) := by
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub
      (A ω) (B ω) (D ω)) 2)
    nlinarith [sq_nonneg (‖A ω-B ω‖ - ‖B ω-D ω‖)]
  have hint : Integrable (fun ω => ‖A ω - D ω‖^2) μ :=
    hi.mono' ((hm.sub hd).norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hle ω))
  refine ⟨hint, (integral_mono hint hi hle).trans_eq ?_⟩
  rw [integral_const_mul, integral_add ha hb]

theorem f_meas (hE : RankWeak.UnitRows μ E) (hn : 0 < n) (z : ℂ) :
    Measurable (fun ω => F μ E n ω z) := by
  have hgeom : Localization.GeometricRows μ (Local.rows E n) (t n) :=
    Localization.rows_of_exponentials hE.scaled (t_pos hn)
  have hm : Measurable (distinctSum n E z) := by
    rw [Occupancy.distinctSum_eq]
    unfold Occupancy.weightedC
    exact Finset.measurable_sum _ fun m _ =>
      measurable_const.indicator (Occupancy.hit_meas hgeom _ m)
  exact (hm.sub_const _).const_mul _

/-- Uniform pointwise second moment on a compact disk. This is the input
    to the analytic disk estimate. -/
theorem pointwise (hE : RankWeak.UnitRows μ E) (hn : 2 ≤ n)
    (hh : 1 ≤ H n) (hz : ‖z‖ ≤ R) :
    Integrable (fun ω => ‖F μ E n ω z - P E n ω z‖^2) μ ∧
    (∫ ω, ‖F μ E n ω z - P E n ω z‖^2 ∂μ) ≤ bound R / H n := by
  obtain ⟨ha,ha'⟩ := Deletion.normalized hE hn hh hz
  obtain ⟨hb,hb'⟩ := independent_error hE hn hh hz
  obtain ⟨hi,hi'⟩ := combine (B := fun ω => centeredRows μ E n ω z)
    ha hb (f_meas hE (show 0 < n by omega) z) (p_meas hE n z)
  refine ⟨hi, hi'.trans ?_⟩
  rw [bound, mul_div_assoc, add_div]
  exact mul_le_mul_of_nonneg_left (add_le_add ha' hb') (by norm_num)

theorem error_L2 (hE : RankWeak.UnitRows μ E) (hn : 2 ≤ n)
    (hh : 1 ≤ H n) (z : ℂ) :
    MemLp (fun ω => F μ E n ω z - P E n ω z) 2 μ := by
  have hm := (f_meas hE (show 0 < n by omega) z).sub (p_meas hE n z)
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    (pointwise hE hn hh (le_refl ‖z‖)).1

theorem error_integrable (hE : RankWeak.UnitRows μ E) (z : ℂ) :
    ∀ᶠ n in atTop, Integrable (fun ω => ‖F μ E n ω z - P E n ω z‖) μ := by
  filter_upwards [eventually_ge_atTop 2,Kernel.tendsto_H.eventually
    (eventually_ge_atTop 1)] with n hn hh
  exact ((error_L2 hE hn hh z).integrable one_le_two).norm

/-- In particular this holds for every real sampling point on the concrete
    product probability space by taking hE = UnitModel.unit_rows. -/
theorem error_limit (hE : RankWeak.UnitRows μ E) (z : ℂ) :
    Tendsto (fun n => ∫ ω, ‖F μ E n ω z - P E n ω z‖ ∂μ) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => Real.sqrt (bound ‖z‖ / H n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (Kernel.tendsto_H.const_div_atTop (bound ‖z‖)).sqrt
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 2,Kernel.tendsto_H.eventually
    (eventually_ge_atTop 1)] with n hn hh
  have hX := (error_L2 hE hn hh z).norm
  have hv := variance_nonneg (fun ω => ‖F μ E n ω z - P E n ω z‖) μ
  rw [variance_def' hX] at hv
  exact Real.le_sqrt_of_sq_le ((sub_nonneg.mp hv).trans (pointwise hE hn hh (le_refl ‖z‖)).2)

end Window.Approx
