import Window.FourierProduct
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! The Gaussian integral for the characteristic-function convention of equation (2). -/
noncomputable section
open MeasureTheory
open scoped Real
namespace Window.Fourier

private theorem normalization :
    (π / -((-(Local.V) / 2 : ℝ) : ℂ)) ^ (1/2 : ℂ) =
      ((2 * π * Local.height : ℝ) : ℂ) := by
  have hv : 0 < Local.V := by unfold Local.V; positivity
  have hp : 0 < 2 * π := Real.two_pi_pos
  have h : Real.sqrt (2 * π / Local.V) = 2 * π * Local.height := by
    unfold Local.height
    rw [Real.sqrt_div hp.le,Real.sqrt_mul hp.le]
    field_simp
    ring_nf
    rw [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ)), Real.sq_sqrt Real.pi_pos.le]
    ring
  rw [← h, Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]
  push_cast
  congr 1
  field_simp
  ring

theorem gaussian_integral (y : ℝ) :
    (∫ u : ℝ, Complex.exp (((-Local.V * u^2 / 2 : ℝ) : ℂ)) * wave (u * y)) =
      (((2 * Real.pi) * (Local.height * Real.exp (-(y / Real.sqrt Local.V)^2 / 2)) : ℝ) : ℂ) := by
  have hv : 0 < Local.V := by unfold Local.V; positivity
  have hb : ((-Local.V/2 : ℝ) : ℂ).re < 0 := by rw [Complex.ofReal_re]; linarith
  have he (u : ℝ) : Complex.exp (((-Local.V * u^2 / 2 : ℝ) : ℂ)) * wave (u*y) =
      Complex.exp (((-Local.V/2 : ℝ) : ℂ) * (u:ℂ)^2 + (Complex.I * y) * u + 0) := by
    rw [wave, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [integral_cexp_quadratic hb (Complex.I * y) 0, normalization]
  conv_rhs => rw [← mul_assoc, Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2
  rw [mul_pow, Complex.I_sq, div_pow, Real.sq_sqrt hv.le]
  push_cast
  have h0 : (Local.V:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  field_simp
  ring

end Window.Fourier
