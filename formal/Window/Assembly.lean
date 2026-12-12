import Window.Reduction
import Window.UnitModel
import Window.GeometricMean
import Window.OrderStatistics

/-!
Assembly in the countable product probability space. The remaining premise
for the marginal ranking and point limits is exactly the two-sum local
estimate, for all integer lattice sites. The full joint limit is separate.
-/

open Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Window.Assembly
open Window.Local Window.Targets

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : ℕ → Ω → ℝ}

theorem weight_integrable (hE : RankWeak.UnitRows μ E) {n : ℕ} (hn : 0 < n) :
    Integrable (weight E n 0) μ := by
  have ht := Model.t_pos hn
  have hp (j : ℕ) : 0 < GeometricMean.summand (Model.t n) j :=
    div_pos (by positivity) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
  apply Integrable.of_integral_ne_zero
  rw [GeometricMean.expectation hE hn]
  exact ((GeometricMean.swap ht).1.tsum_pos (fun i => (hp i).le) 0 (hp 0)).ne'

theorem small_shift (hE : RankWeak.UnitRows μ E) : SmallShift μ E :=
  PrefixVariance.smallShift_of_mean hE (GeometricMean.distance_zero hE)
    ((eventually_gt_atTop 0).mono (fun _ hn => weight_integrable hE hn))

/-- Equation (2) on a specific product probability space, proved in Window.Fourier.local_limit. -/
def LatticeEstimate : Prop := LocalLimit UnitModel.μ UnitModel.E

theorem bin_comparison_of_lattice (h : LatticeEstimate) :
    RankWeak.BinComparison UnitModel.μ UnitModel.E :=
  Reduction.compare UnitModel.unit_rows h (small_shift UnitModel.unit_rows)

theorem ranked_and_vague_of_lattice (h : LatticeEstimate)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hf : p ≠ ⊤) :
    RankedLimit p ∧ PointLimit p hf :=
  Reduction.ranks UnitModel.unit_rows h (small_shift UnitModel.unit_rows) p hp hf

/-- The random points in (7) exist in an explicit countable product model. -/
def samples (i : ℕ) (ω : ℕ → ℝ) : ℝ := ω i / ((i:ℝ) + 1)

theorem samples_law : Extremes.ScaledExponentials UnitModel.μ samples :=
  UnitModel.unit_rows.scaled

theorem generating_product {x s : ℝ} (hx : 0 < x) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (∫ ω, s ^ (Extremes.above samples x ω).ncard ∂UnitModel.μ) =
      ∏' j, (1 + (s-1) * Extremes.q x j) :=
  Extremes.pgf samples_law hx hs

theorem maximum {x : ℝ} (hx : 0 < x) :
    UnitModel.μ.real {ω | OrderStatistics.statistic samples 0 ω ≤ x} =
      ∏' j, (1 - Extremes.q x j) :=
  OrderStatistics.largest samples_law hx

theorem second_largest {x : ℝ} (hx : 0 < x) :
    UnitModel.μ.real {ω | OrderStatistics.statistic samples 1 ω ≤ x} =
      (∏' j, (1 - Extremes.q x j)) * (1 + ∑' j, Extremes.q x j / (1 - Extremes.q x j)) :=
  OrderStatistics.second samples_law hx

end Window.Assembly
