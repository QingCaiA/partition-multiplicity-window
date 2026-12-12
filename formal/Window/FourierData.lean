import Window.Assembly

/-! Frequency conventions used in the uniform local limit proof.
Physical part j+1 is stored in row j. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace Window.Fourier

def factor (t θ : ℝ) (j : ℕ) : ℂ :=
  ((1 - Extremes.q t j : ℝ) : ℂ) /
    (1 - (Extremes.q t j : ℂ) * Complex.exp (((θ * ((j:ℝ)+1) : ℝ) : ℂ) * Complex.I))

def cf (n start : ℕ) (θ : ℝ) : ℂ :=
  ∫ ω, Complex.exp (((θ * Local.weight UnitModel.E n start ω : ℝ) : ℂ) * Complex.I) ∂UnitModel.μ

def mean (n start : ℕ) : ℝ :=
  ∫ ω, Local.weight UnitModel.E n start ω ∂UnitModel.μ

def centered (n start : ℕ) (θ : ℝ) : ℂ :=
  cf n start θ * Complex.exp (((-θ * mean n start : ℝ) : ℂ) * Complex.I)

end Window.Fourier
