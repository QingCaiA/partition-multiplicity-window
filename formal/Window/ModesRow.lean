import Window.CentralRow
import Window.FourierProduct

/-!
# Single-row input to the analytic modes

The row noise is the centered square root of a mean-one exponential sample.
We derive its moments and a uniform cubic comparison of its characteristic
function with the corresponding centered Gaussian characteristic function.
-/

open Filter MeasureTheory ProbabilityTheory Complex
open scoped Topology BigOperators
noncomputable section
namespace Window.Modes
open Window.UnitModel Window.Fourier

def shift : ℝ := Real.sqrt Real.pi / 2
def variance : ℝ := 1 - Real.pi / 4
def noise (x : ℝ) := Real.sqrt x - shift

theorem variance_nonneg : 0 ≤ variance := by
  unfold variance
  linarith [Real.pi_lt_four]

private theorem row_map (j : ℕ) : μ.map (E j) = μ.map (E 0) := by
  have hm (i : ℕ) : μ.map (E i) = expMeasure 1 := by
    ext s hs
    rw [Measure.map_apply (show Measurable (E i) from measurable_pi_apply i) hs]
    exact marginal i hs
  rw [hm, hm]

private theorem row_moment {a : ℝ} (ha : 0 < a) (j : ℕ) :
    (∫ ω, ‖E j ω‖ ^ a ∂μ) = Real.Gamma (a + 1) := by
  have hm : Measurable (fun x : ℝ => ‖x‖ ^ a) := measurable_id.norm.pow_const _
  have he (i : ℕ) : (∫ x, ‖x‖ ^ a ∂μ.map (E i)) = ∫ ω, ‖E i ω‖ ^ a ∂μ :=
    integral_map (measurable_pi_apply i).aemeasurable hm.aestronglyMeasurable
  rw [← he j, row_map, he]
  simpa only [RankTransfer.row, Nat.cast_zero, zero_add, div_one, Real.one_rpow,
    one_div, inv_one, mul_one] using Extremes.row_moment unit_rows.scaled ha 0

private theorem positiveE : ∀ᵐ ω ∂μ, 0 < E 0 ω := by
  filter_upwards [Extremes.positive_ae unit_rows.scaled] with ω hω
  simpa [RankTransfer.row] using hω 0

private def R (ω : ℕ → ℝ) := Real.sqrt (E 0 ω)
private def Z (ω : ℕ → ℝ) := noise (E 0 ω)

private theorem rawMoment (m : ℕ) (hm : 0 < m) :
    (∫ ω, R ω ^ m ∂μ) = Real.Gamma ((1/2:ℝ) * m + 1) := by
  rw [← row_moment (show 0 < (1/2:ℝ) * m by positivity) 0]
  apply integral_congr_ae
  filter_upwards [positiveE] with ω hω
  rw [R, Real.norm_of_nonneg hω.le, Real.sqrt_eq_rpow, Real.rpow_mul_natCast hω.le]

private theorem rawInt (m : ℕ) (hm : 0 < m) :
    Integrable (fun ω => R ω ^ m) μ := by
  apply Integrable.of_integral_ne_zero
  rw [rawMoment m hm]
  exact (Real.Gamma_pos_of_pos (by positivity)).ne'

private theorem rawFirst : (∫ ω, R ω ∂μ) = shift := by
  have h := rawMoment 1 (by decide)
  rw [Nat.cast_one, mul_one, Real.Gamma_add_one (by norm_num : (1/2:ℝ) ≠ 0),
    Real.Gamma_one_half_eq] at h
  simp only [pow_one] at h
  rw [h, shift]; ring

private theorem rawSecond : (∫ ω, R ω ^ 2 ∂μ) = 1 := by
  rw [rawMoment 2 (by decide), show (1/2:ℝ) * ((2:ℕ):ℝ) = 1 by norm_num,
    Real.Gamma_add_one one_ne_zero, Real.Gamma_one, one_mul]

private theorem rawInt1 : Integrable R μ := by simpa using rawInt 1 (by decide)

private theorem noiseInt : Integrable Z μ := rawInt1.sub (integrable_const _)

private theorem noiseFirst : (∫ ω, Z ω ∂μ) = 0 := by
  change (∫ ω, R ω - shift ∂μ) = 0
  rw [integral_sub rawInt1 (integrable_const _), rawFirst]
  simp

private theorem noiseSecond : (∫ ω, Z ω ^ 2 ∂μ) = variance := by
  have he : (fun ω => Z ω ^ 2) = fun ω => R ω ^ 2 - (2 * shift) * R ω + shift ^ 2 := by
    funext ω; unfold Z R noise; ring
  have hi : Integrable (fun ω => R ω ^ 2 - (2 * shift) * R ω) μ :=
    (rawInt 2 (by decide)).sub (rawInt1.const_mul (2 * shift))
  rw [he, integral_add hi (integrable_const _),
    integral_sub (rawInt 2 (by decide)) (rawInt1.const_mul _), integral_const_mul,
    rawFirst, rawSecond, integral_const, measureReal_univ_eq_one, one_smul]
  unfold variance shift
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

private theorem noiseSqInt : Integrable (fun ω => Z ω^2) μ := by
  apply Integrable.of_integral_ne_zero
  rw [noiseSecond, variance]
  linarith [Real.pi_lt_four]

private theorem noiseCubeInt : Integrable (fun ω => |Z ω|^3) μ := by
  have hme : Measurable Z :=
    ((measurable_pi_apply 0).sqrt.sub_const shift)
  refine (((rawInt 3 (by decide)).add (integrable_const (shift^3))).const_mul 4).mono'
    (hme.abs.pow_const (3:ℕ)).aestronglyMeasurable ?_
  filter_upwards with ω
  have hr : 0 ≤ R ω := Real.sqrt_nonneg _
  have hs : 0 ≤ shift := by unfold shift; positivity
  change ‖|R ω - shift|^3‖ ≤ 4 * (R ω^3 + shift^3)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ |R ω - shift|^3)]
  have hb : |R ω - shift| ≤ R ω + shift := by apply abs_le.mpr; constructor <;> linarith
  refine (pow_le_pow_left₀ (abs_nonneg _) hb 3).trans ?_
  nlinarith [mul_nonneg (add_nonneg hr hs) (sq_nonneg (R ω - shift))]

/-- Characteristic function of a single normalized mode. -/
def phi (a : ℝ) := ∫ ω, wave (a * noise (E 0 ω)) ∂μ

theorem phi_eq (a : ℝ) (j : ℕ) :
    (∫ ω, wave (a * noise (E j ω)) ∂μ) = phi a := by
  have hm : Measurable (fun y : ℝ => wave (a * noise y)) :=
    wave_continuous.measurable.comp ((measurable_id.sqrt.sub_const shift).const_mul a)
  have he (i : ℕ) := integral_map (μ := μ) (φ := E i)
    (measurable_pi_apply i).aemeasurable hm.aestronglyMeasurable
  have hj := he j
  rw [row_map j] at hj
  exact hj.symm.trans (he 0)

theorem phi_norm (a : ℝ) : ‖phi a‖ ≤ 1 := by
  unfold phi
  simpa using norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun ω => wave (a * noise (E 0 ω))) (C := 1)
    (Eventually.of_forall fun _ => (wave_norm _).le)

def thirdAbs := ∫ ω, |Z ω| ^ 3 ∂μ

private theorem phi_quadratic (a : ℝ) :
    ‖phi a - 1 + ((a:ℂ)^2/2) * variance‖ ≤ (4 * |a|^3) * thirdAbs := by
  let u := (a:ℂ)*I
  let v := (a:ℂ)^2/2
  let G := fun ω => wave (a * Z ω)
  let F := fun ω => G ω - 1 - u * (Z ω : ℂ) + v * ((Z ω ^ 2 : ℝ) : ℂ)
  have hG : Integrable G μ := by
    have hm : Measurable Z := (measurable_pi_apply 0).sqrt.sub_const shift
    apply (integrable_const (μ := μ) (1:ℝ)).mono'
      (wave_continuous.measurable.comp (hm.const_mul a)).aestronglyMeasurable
    exact Eventually.of_forall fun _ => (wave_norm _).le
  have hU : Integrable (fun x => u * (Z x : ℂ)) μ := (noiseInt.ofReal (𝕜 := ℂ)).const_mul u
  have hV : Integrable (fun x => v * ((Z x ^ 2 : ℝ) : ℂ)) μ :=
    (noiseSqInt.ofReal (𝕜 := ℂ)).const_mul v
  have hi : (∫ ω, F ω ∂μ) = phi a - 1 + ((a:ℂ)^2/2) * variance := by
    have hG1 : Integrable (fun ω => G ω - 1) μ := hG.sub (integrable_const _)
    have hG2 : Integrable (fun ω => G ω - 1 - u * (Z ω : ℂ)) μ := hG1.sub hU
    refine (integral_add hG2 hV).trans ?_
    refine (congrArg₂ (· + ·) (integral_sub hG1 hU) rfl).trans ?_
    rw [integral_sub hG (integrable_const _),
      integral_const_mul, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
      noiseFirst, noiseSecond, integral_const, measureReal_univ_eq_one, one_smul,
      Complex.ofReal_zero, mul_zero, sub_zero]
    rfl
  rw [← hi, thirdAbs, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (noiseCubeInt.const_mul _)
  filter_upwards with ω
  have he : F ω = Complex.exp (((a*Z ω:ℝ):ℂ) * I) - 1 -
      ((a*Z ω:ℝ):ℂ) * I + ((a*Z ω:ℝ):ℂ)^2/2 := by
    unfold F G wave u v
    push_cast
    ring
  rw [he]
  refine (Central.imaginary_cubic _).trans_eq ?_
  rw [abs_mul, mul_pow, ← mul_assoc]

def gaussian (a : ℝ) : ℂ := Complex.exp (((-variance * a^2 / 2 : ℝ) : ℂ))

theorem gaussian_norm (a : ℝ) : ‖gaussian a‖ ≤ 1 := by
  rw [gaussian, Complex.norm_exp, Complex.ofReal_re, Real.exp_le_one_iff]
  have h := variance_nonneg
  nlinarith [mul_nonneg h (sq_nonneg a)]

def C := 4 * thirdAbs + 2

theorem two_le_C : 2 ≤ C := by
  have h : 0 ≤ thirdAbs := integral_nonneg fun _ => by dsimp only; positivity
  unfold C
  linarith

private theorem gaussian_quadratic {a : ℝ} (ha : |a| ≤ 1) :
    ‖gaussian a - 1 + ((a:ℂ)^2/2) * variance‖ ≤ |a|^3 := by
  let b := -variance * a^2 / 2
  have hb : b ≤ 0 := by
    unfold b
    nlinarith [mul_nonneg variance_nonneg (sq_nonneg a)]
  have hv : variance ≤ 1 := by
    unfold variance
    linarith [Real.pi_pos]
  have hq : ‖(b:ℂ)‖ ≤ |a|^2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hb, sq_abs]
    unfold b
    nlinarith [mul_le_mul_of_nonneg_right hv (sq_nonneg a)]
  have h2 : |a|^2 ≤ 1 := pow_le_one₀ (abs_nonneg _) ha
  have hh : ((a:ℂ)^2/2) * variance = -(b:ℂ) := by
    unfold b
    push_cast
    ring
  rw [hh, ← sub_eq_add_neg]
  refine (Complex.norm_exp_sub_one_sub_id_le (hq.trans h2)).trans ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) hq 2).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_of_le_one (abs_nonneg _) ha (by decide : 3 ≤ 2*2)

/-- A single uniform constant works at all real frequencies, including zero. -/
theorem phi_gaussian (a : ℝ) : ‖phi a - gaussian a‖ ≤ C * |a|^3 := by
  rcases le_total |a| 1 with ha | ha
  · have he : phi a - gaussian a =
        (phi a - 1 + ((a:ℂ)^2 / 2) * variance) -
        (gaussian a - 1 + ((a:ℂ)^2 / 2) * variance) := by ring
    rw [he]
    refine (norm_sub_le _ _).trans ((add_le_add (phi_quadratic a) (gaussian_quadratic ha)).trans ?_)
    unfold C
    nlinarith [show 0 ≤ |a|^3 by positivity]
  · refine (norm_sub_le _ _).trans ((add_le_add (phi_norm _) (gaussian_norm _)).trans ?_)
    rw [one_add_one_eq_two]
    exact two_le_C.trans (le_mul_of_one_le_right (by linarith [two_le_C]) (one_le_pow₀ ha))

end Window.Modes
