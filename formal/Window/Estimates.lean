import Window.Split
import Window.Disk
import Window.BinTransfer
import Window.Upgrade

/-!
Formal specifications of the outstanding analytic estimates. These are
definitions of propositions, with no inhabitant postulated. The projection and
transfer theorems below display the hypotheses that would still have to be
discharged. The law of a partition here is exactly the finite uniform mean.
-/
noncomputable section
open Filter MeasureTheory Real Set
open scoped ENNReal Topology
namespace Window.Estimates
open Window.Targets Window.Model
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : ℕ → Ω → ℝ}

/-- The two remaining probabilistic inputs for the ranking argument. -/
def BothLocalEstimates : Prop :=
  ∀ (S : Type) [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (e : ℕ → S → ℝ), RankWeak.UnitRows ν e →
      Local.LocalLimit ν e ∧ Local.SmallShift ν e

def bins (n : ℕ) (E : ℕ → Ω → ℝ) (ω : Ω) : Finset ℕ :=
  ((Finset.range (RankTransfer.J n)).image (fun i => Local.rows E n i ω)).erase 0

def distinctSum (n : ℕ) (E : ℕ → Ω → ℝ) (z : ℂ) (ω : Ω) : ℂ :=
  ∑ m ∈ bins n E ω, if m ≤ n then (m : ℂ) ^ exponent n z else 0

/-- Centered analytic sum using the paper's three-log cutoff J. -/
def F (μ : Measure Ω) (E : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (z : ℂ) : ℂ :=
  (Real.sqrt (t n / H n) : ℂ) *
    (distinctSum n E z ω - ∫ w, distinctSum n E z w ∂μ)

/-- Independent row approximation with exactly K terms (zero-based rows). -/
def P (E : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (z : ℂ) : ℂ :=
  (1 / Real.sqrt (H n) : ℂ) * ∑ i ∈ Finset.range ⌊1 / eps n⌋₊,
    Complex.exp (z * ((1 - Real.log ((i:ℝ)+1) / H n : ℝ) : ℂ)) /
      (Real.sqrt ((i:ℝ)+1) : ℂ) * ((Real.sqrt (E i ω) - Real.sqrt Real.pi / 2 : ℝ) : ℂ)

def errorSet (μ : Measure Ω) (E : ℕ → Ω → ℝ) (n : ℕ) (R : ℝ) (ω : Ω) :=
  (fun z => ‖F μ E n ω z - P E n ω z‖ ^ 2) '' Metric.closedBall 0 R

/-- Equation (4). Boundedness and integrability are part of the target. -/
def DiskApproximation : Prop :=
  ∀ (S : Type) [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (e : ℕ → S → ℝ), RankWeak.UnitRows ν e → ∀ R : ℝ, 0 ≤ R →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
        (∀ z : ℂ, Integrable (distinctSum n e z) ν) ∧
        (∀ᵐ w ∂ν, BddAbove (errorSet ν e n R w)) ∧
        Integrable (fun w => sSup (errorSet ν e n R w)) ν ∧
        (∫ w, sSup (errorSet ν e n R w) ∂ν) ≤ C / H n

/-- Exact occupancy statistic and covariance (8) for each finite test list. -/
def OccupancyLimit : Prop :=
  ∀ (k : ℕ) (f : Fin k → Vague.Test),
    ∃ (S : Type) (_ : MeasurableSpace S) (ν : Measure S), IsProbabilityMeasure ν ∧
      ∃ Z : S → Fin k → ℝ, OccupancyLaw ν f Z ∧
        Weak (fun _ q i => U (Vague.extendZero (f i)) q) ν Z

set_option maxHeartbeats 1200000 in
theorem occupancy_of_joint (h : JointLimit) : OccupancyLimit := by
  intro k f
  obtain ⟨S,m,ν,hν,_,_,_,Z,_,_,hZ,_,hw⟩ :=
    h 2 (by norm_num) (by norm_num) k f
  exact ⟨S,m,ν,hν,Z,hZ,hw.map (fun v => v.2.2) (continuous_snd.comp continuous_snd)⟩

theorem compare_of_local (hE : RankWeak.UnitRows μ E)
    (h : Local.LocalLimit μ E) (hs : Local.SmallShift μ E)
    (hid : BinTransfer.PrefixIdentity μ E (Local.ratio μ E)) :
    RankWeak.BinComparison μ E := by
  obtain ⟨hl,he⟩ := Local.likelihood_convergence hE h hs
  exact BinTransfer.bin_comparison hE (Local.mass_lower h hs) hid hl he

theorem ranks_of_local {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (hp' : 1 < p)
    (hE : RankWeak.UnitRows μ E) (h : Local.LocalLimit μ E) (hs : Local.SmallShift μ E)
    (hid : BinTransfer.PrefixIdentity μ E (Local.ratio μ E)) :
    RankedLimit p ∧ PointLimit p hp := by
  have hw := compare_of_local hE h hs hid
  have hr := RankWeak.ranked_of_bin_comparison hp hp' hE hw
  exact ⟨hr, points_of_ranked hp hr⟩

end Window.Estimates
