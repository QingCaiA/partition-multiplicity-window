import Window.Deletion
import Window.Occupancy

/-! Predictable variance for categorical jumps. The row model determines
the meaning of the coefficients and the mass parameter. -/
noncomputable section
namespace Window.Predictable
open Window.Localization

variable {Ω : Type}

def rowVar (_M : ℕ → Ω → ℕ) (t : ℝ) (s : Finset ℕ) (A : ℕ → ℕ → Ω → ℝ)
    (j : ℕ) (ω : Ω) :=
  (∑ m ∈ s, A j m ω ^ 2 * mass t j m) -
    (∑ m ∈ s, A j m ω * mass t j m)^2

def total (M : ℕ → Ω → ℕ) (t : ℝ) (s : Finset ℕ) (A : ℕ → ℕ → Ω → ℝ)
    (J : ℕ) (ω : Ω) :=
  ∑ j ∈ Finset.range J, rowVar M t s A j ω

def weights (n : ℕ) (f : Vague.Test) (m : ℕ) :=
  Real.sqrt (Model.eps n) * Vague.extendZero f (Model.eps n * m)

def coeffs (E : ℕ → Ω → ℝ) (n : ℕ) (f : Vague.Test) :=
  Deletion.weighted (Local.rows E n) (Model.t n) 0 (RankTransfer.J n) (weights n f)

end Window.Predictable
