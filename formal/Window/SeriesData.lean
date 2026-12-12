import Window.Local

/-!
# Coefficients in the centered characteristic function

Both indices use zero-based numbering. The positive part size is j+1 and
the positive index in the logarithm series is k+1. The cutoff only removes
terms from the first index.
-/
noncomputable section
namespace Window.Series

def term (n start r j k : ℕ) : ℝ :=
  if j < start then 0 else
    ((j:ℝ)+1)^r * ((k:ℝ)+1)^(r-1) *
      Real.exp (-(Model.t n) * ((j:ℝ)+1) * ((k:ℝ)+1))

def total (n start r : ℕ) : ℝ := ∑' j, ∑' k, term n start r j k

theorem term_nonneg (n start r j k : ℕ) : 0 ≤ term n start r j k := by
  unfold term
  split <;> positivity

end Window.Series
