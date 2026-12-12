import Window.FourierProduct
import Window.Characteristic
import Window.Upgrade

/-!
# Observable form of asymptotic independence

The convergence assumption in this file concerns the joint Fourier transform
minus the product of the three marginal transforms, all on the *same* finite
uniform population of integer partitions. No limiting space occurs in it.
-/
noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal Window.Derivatives BoundedContinuousFunction
namespace Window.Joint
open Window.Model Window.Derivatives Window.Targets Window.Fourier
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

def avg (n : ℕ) (g : Nat.Partition n → ℂ) :=
  (∑ q, g q) / (Fintype.card (Nat.Partition n) : ℂ)

def analyticSignal {n d : ℕ} (x c : Fin d → ℝ) (q : Nat.Partition n) :=
  wave (∑ i, c i * (Model.X q (x i : ℂ)).re)

def rankSignal (p : ℝ≥0∞) [Fact (1 ≤ p)] {n r : ℕ} (b : Fin r → ℝ) (q : Nat.Partition n) :=
  wave (∑ i, b i * Model.Y p q (i.val))

def binSignal {n : ℕ} (f : Fin k → Vague.Test) (v : Fin k → ℝ) (q : Nat.Partition n) :=
  wave (∑ i, v i * Model.U (Vague.extendZero (f i)) q)

def Factorization (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Fin k → Vague.Test) : Prop :=
  ∀ (d r : ℕ) (x c : Fin d → ℝ) (b : Fin r → ℝ) (v : Fin k → ℝ),
    Tendsto (fun n =>
      avg n (fun q => analyticSignal x c q * rankSignal p b q * binSignal f v q) -
      avg n (analyticSignal x c) * avg n (rankSignal p b) * avg n (binSignal f v))
      atTop (𝓝 0)

end Window.Joint
