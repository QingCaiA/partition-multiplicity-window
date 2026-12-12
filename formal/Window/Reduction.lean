import Window.Estimates
import Window.PrefixIdentity

/-! End-to-end *conditional* implications for the actual uniform partition model.
The inputs are the two analytic estimates in Window.Local. There is no
assumed equality of ranked laws, bin tests, couplings or conditional laws. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Window.Reduction
open Window.Local Window.Targets
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : ℕ → Ω → ℝ}

theorem compare (hE : RankWeak.UnitRows μ E) (h : LocalLimit μ E) (hs : SmallShift μ E) :
    RankWeak.BinComparison μ E := by
  obtain ⟨hl,he⟩ := likelihood_convergence hE h hs
  exact BinTransfer.bin_comparison hE (mass_lower h hs)
    (BinTransfer.prefix_identity hE hl) hl he

theorem ranks (hE : RankWeak.UnitRows μ E) (h : LocalLimit μ E) (hs : SmallShift μ E)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hf : p ≠ ⊤) :
    RankedLimit p ∧ PointLimit p hf := by
  have hr := RankWeak.ranked_of_bin_comparison hf hp hE (compare hE h hs)
  exact ⟨hr, points_of_ranked hf hr⟩

end Window.Reduction
