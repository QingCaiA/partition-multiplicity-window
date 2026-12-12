import Window.RankWeak
import Window.SizeLower
import Window.Likelihood

/-! Integer-indexed masses for (2). For rows numbered from zero, frontSum length
J leaves exactly the indices in [J,∞). The event is stated via eventual partial
sums to avoid a convention for the sum of a divergent series. -/
noncomputable section
open Filter MeasureTheory
namespace Window.Local
variable {Ω : Type} [MeasurableSpace Ω]

def rows (E : ℕ → Ω → ℝ) (n : ℕ) :=
  Conditioning.row (Model.t n) (fun j ω => RankTransfer.row E ω j)

def frontSum (E : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℕ :=
  ∑ j ∈ Finset.range (RankTransfer.J n), (j+1) * rows E n j ω

def event (E : ℕ → Ω → ℝ) (n start : ℕ) (a : ℤ) : Set Ω :=
  {ω | ∀ᶠ k in atTop, ((∑ j ∈ Finset.Ico start k, (j+1) * rows E n j ω : ℕ) : ℤ) = a}

def ratio (μ : Measure Ω) (E : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  μ.real (event E n (RankTransfer.J n) ((n:ℤ) - frontSum E n ω)) /
    μ.real (Conditioning.sizeEvent (Model.t n) (fun j ω => RankTransfer.row E ω j) n)

end Window.Local
