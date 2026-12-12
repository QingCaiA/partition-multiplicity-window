import Window.ApproxRow
import Window.Moment

/-! Integrability and mean-square control of one row and its limiting mode. -/
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
namespace Window.Approx
open Window.Model Window.Deletion Window.Estimates

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : ℕ → Ω → ℝ} {n j : ℕ} {z : ℂ} {R : ℝ}

theorem positiveE (hE : RankWeak.UnitRows μ E) (j : ℕ) :
    ∀ᵐ ω ∂μ, 0 < E j ω := by
  filter_upwards [Extremes.positive_ae hE.scaled] with ω hω
  simpa only [zero_mul] using (lt_div_iff₀ (show 0 < (j:ℝ)+1 by positivity)).mp
    (show 0 < E j ω / ((j:ℝ)+1) from hω j)

theorem moment (hE : RankWeak.UnitRows μ E) {a : ℝ} (ha : 0 < a) (j : ℕ) :
    (∫ ω, ‖E j ω‖ ^ a ∂μ) = Real.Gamma (a+1) := by
  have h := Extremes.row_moment hE.scaled ha j
  have hp : 0 < (j:ℝ)+1 := by positivity
  have hp' := Real.rpow_pos_of_pos hp a
  simp only [RankTransfer.row,norm_div,Real.norm_of_nonneg hp.le,
    Real.div_rpow (norm_nonneg _) hp.le, integral_div] at h
  rw [mul_one_div] at h
  exact (div_left_inj' hp'.ne').mp h

theorem sqrt_mean (hE : RankWeak.UnitRows μ E) (j : ℕ) :
    (∫ ω, Real.sqrt (E j ω) ∂μ) = Real.sqrt Real.pi / 2 := by
  have hm := moment hE (show (0:ℝ)<1/2 by norm_num) j
  rw [Real.Gamma_add_one (by norm_num : (1/2:ℝ) ≠ 0),Real.Gamma_one_half_eq] at hm
  refine Eq.trans ?_ (hm.trans (by ring))
  refine integral_congr_ae ?_
  filter_upwards [positiveE hE j] with ω hω
  rw [Real.norm_of_nonneg hω.le,Real.sqrt_eq_rpow]

theorem sqrt_int (hE : RankWeak.UnitRows μ E) (j : ℕ) :
    Integrable (fun ω => Real.sqrt (E j ω)) μ := by
  apply Integrable.of_integral_ne_zero
  rw [sqrt_mean hE]
  positivity

private theorem majorant (hE : RankWeak.UnitRows μ E) (j : ℕ) :
    Integrable (fun ω => 2 + 2 * ‖E j ω‖^2) μ ∧
    (∫ ω, 2 + 2 * ‖E j ω‖^2 ∂μ) = 6 := by
  have hm : (∫ ω, ‖E j ω‖^2 ∂μ) = 2 := by
    have hh := moment hE (show (0:ℝ)<2 by norm_num) j
    rw [Real.Gamma_add_one (show (2:ℝ) ≠ 0 by norm_num)] at hh
    simpa only [Real.rpow_two, show Real.Gamma 2 = 1 by simp, mul_one] using hh
  have hi : Integrable (fun ω => ‖E j ω‖^2) μ :=
    Integrable.of_integral_ne_zero (by rw [hm]; norm_num)
  refine ⟨(integrable_const _).add (hi.const_mul _),?_⟩
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul,hm]
  norm_num

theorem deviation_meas (n j : ℕ) (z : ℂ) : Measurable (deviation n j z) := by
  unfold deviation
  refine Measurable.sub (Measurable.const_mul ?_ _) ?_
  · exact (measurable_of_countable (rowWeight n z)).comp
      ((Nat.floor_mono (R := ℝ)).measurable.comp (measurable_id.div_const _))
  · exact (Complex.continuous_ofReal.measurable.comp measurable_id.sqrt).const_mul _

theorem deviation_second (hE : RankWeak.UnitRows μ E) (hn : 2 ≤ n) (hh : 1 ≤ H n)
    (hj : j ∈ Finset.range (K n)) (hz : ‖z‖ ≤ R) :
    MemLp (fun ω => deviation n j z (E j ω)) 2 μ ∧
    (∫ ω, ‖deviation n j z (E j ω)‖^2 ∂μ) ≤ 6 * constant R / H n := by
  let f := fun ω => deviation n j z (E j ω)
  let B := constant R / H n
  have hp := H_pos hn
  have hR := constant_pos R
  have hm : Measurable f := (deviation_meas n j z).comp (hE.meas j)
  let g := fun ω => B * (2 + 2 * ‖E j ω‖^2)
  have hi : Integrable g μ := (majorant hE j).1.const_mul _
  have hle : ∀ᵐ ω ∂μ, ‖f ω‖ ^ 2 ≤ g ω := by
    filter_upwards [positiveE hE j] with ω hw
    refine (error_bound hn hh hj hz hw.le).trans ?_
    unfold g B
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hp.le
    apply mul_le_mul_of_nonneg_left _ hR.le
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (E j ω - 1)]
  have hs : Integrable (fun ω => ‖f ω‖ ^ 2) μ := by
    apply hi.mono' (hm.norm.pow_const 2).aestronglyMeasurable
    exact hle.mono fun _ hω => le_trans (Real.norm_of_nonneg (sq_nonneg _)).le hω
  refine ⟨(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hs,
    (integral_mono_ae hs hi hle).trans_eq ?_⟩
  unfold g B
  rw [integral_const_mul, (majorant hE j).2]
  ring

/-- Deterministic coefficient shared by the two row expressions. -/
def beta (n j : ℕ) := 1 / Real.sqrt (H n) * (1 / Real.sqrt ((j:ℝ)+1))

private def oneError (n j : ℕ) (z : ℂ) (x : ℝ) : ℂ :=
  if j ∈ Finset.range (K n) then (beta n j : ℂ) * deviation n j z x else 0

def err (E : ℕ → Ω → ℝ) (n : ℕ) (z : ℂ) (j : ℕ) (ω : Ω) :=
  oneError n j z (E j ω)

omit [IsProbabilityMeasure μ] in
theorem err_indep (hE : RankWeak.UnitRows μ E) (n : ℕ) (z : ℂ) :
    iIndepFun (err E n z) μ := by
  apply hE.indep.comp (fun j => oneError n j z)
  intro j
  unfold oneError
  by_cases hj : j ∈ Finset.range (K n)
  · simp only [oneError,if_pos hj]
    exact (deviation_meas n j z).const_mul _
  · simp only [oneError,if_neg hj]
    exact measurable_const

theorem err_L2 (hE : RankWeak.UnitRows μ E) (hn : 2 ≤ n) (hh : 1 ≤ H n)
    (z : ℂ) (j : ℕ) : MemLp (err E n z j) 2 μ := by
  unfold err oneError
  by_cases hj : j ∈ Finset.range (K n)
  · simp only [err,oneError,if_pos hj]
    exact (deviation_second hE hn hh hj (le_refl ‖z‖)).1.const_mul _
  · simp only [err,oneError,if_neg hj]
    exact memLp_const _

private theorem beta_sum (hn : 2 ≤ n) (hh : 1 ≤ H n) :
    (∑ j ∈ Finset.range (K n), (beta n j)^2) ≤ 2 := by
  have ht := t_pos (show 0 < n by omega)
  have he : 0 < eps n := Real.sqrt_pos.mpr ht
  have hH := H_pos hn
  have h1 : 1 ≤ 1/eps n := (one_le_div he).mpr
    (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using (t_lt_one hn).le⟩)
  have hb := harmonic_floor_le_one_add_log (1/eps n) h1
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hb
  have hl : Real.log (1/eps n) = H n/2 := by
    rw [eps,← Real.sqrt_one, ← Real.sqrt_div zero_le_one, Real.log_sqrt (by positivity)]
    rfl
  rw [hl] at hb
  have hs : (∑ j ∈ Finset.range (K n), ((j:ℝ)+1)⁻¹) ≤ 1 + H n/2 := by
    change (∑ i ∈ Finset.Icc 1 (K n), (i:ℝ)⁻¹) ≤ _ at hb
    rw [← Nat.Ico_succ_right, Finset.sum_Ico_eq_sum_range,Nat.succ_sub_one] at hb
    simpa only [Nat.add_comm 1, Nat.cast_succ] using hb
  have heq (j : ℕ) : (beta n j)^2 = ((j:ℝ)+1)⁻¹ / H n := by
    rw [beta,mul_pow,div_pow,div_pow,Real.sq_sqrt hH.le,Real.sq_sqrt (by positivity)]
    ring
  simp_rw [heq]
  rw [← Finset.sum_div,div_le_iff₀ hH]
  linarith

theorem err_bound (hE : RankWeak.UnitRows μ E) (hn : 2 ≤ n) (hh : 1 ≤ H n)
    (hz : ‖z‖ ≤ R) :
    (∑ j ∈ Finset.range (K n), ∫ ω, ‖err E n z j ω‖ ^ 2 ∂μ) ≤
      12 * constant R / H n := by
  have hH := H_pos hn
  have hp := constant_pos R
  calc
    _ ≤ ∑ j ∈ Finset.range (K n), (beta n j)^2 * (6 * constant R / H n) := by
      refine Finset.sum_le_sum fun j hj => ?_
      simp only [err,oneError,if_pos hj,norm_mul,mul_pow,Complex.norm_real,
        Real.norm_eq_abs, sq_abs, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (deviation_second hE hn hh hj hz).2 (sq_nonneg _)
    _ ≤ 2 * (6 * constant R / H n) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (beta_sum hn hh) (by positivity)
    _ = _ := by ring

omit [MeasurableSpace Ω] in
theorem err_eq (E : ℕ → Ω → ℝ) (hn : 2 ≤ n) (hj : j ∈ Finset.range (K n))
    (z : ℂ) (ω : Ω) :
    err E n z j ω =
      (Real.sqrt (t n / H n) : ℂ) * rowWeight n z (Local.rows E n j ω) -
        ((beta n j : ℂ) * phase n j z) * (Real.sqrt (E j ω) : ℂ) := by
  have ht := t_pos (show 0 < n by omega)
  have hp : 0 < (j:ℝ)+1 := by positivity
  have hp' := Real.sqrt_pos.mpr hp
  have hh := Real.sqrt_pos.mpr (H_pos hn)
  have he : beta n j * Real.sqrt (mesh n j) = Real.sqrt (t n / H n) := by
    rw [beta,mesh, Real.sqrt_div ht.le, Real.sqrt_mul ht.le]
    field_simp
    ring
  have hrow : ⌊E j ω / mesh n j⌋₊ = Local.rows E n j ω := by
    unfold Local.rows Conditioning.row RankTransfer.row mesh
    rw [mul_comm (t n), div_mul_eq_div_div]
  rw [err, oneError, if_pos hj, deviation, hrow, mul_sub, ← mul_assoc, ← mul_assoc,
    ← Complex.ofReal_mul, he]

end Window.Approx
