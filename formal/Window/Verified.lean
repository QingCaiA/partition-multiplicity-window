import Window.Manuscript
import Window.Realization
import Window.WeightVariance
import Window.ModeCut
import Window.OccupancyCut
import Window.Matching

/-! Public entry points with a literal real exponent. Mathlib's lp uses
extended nonnegative reals, so we construct the positive finite exponent
and its order instance directly from the hypothesis in the manuscript. -/
noncomputable section
open scoped ENNReal

namespace Window

theorem exponent_gt_one (p : ℝ) (hp : 1 < p) : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
  simpa using (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < p)).mpr hp

/-- Both ranked and point-measure limits for each real p > 1. -/
theorem ranked_point_real (p : ℝ) (hp : 1 < p) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨(exponent_gt_one p hp).le⟩
    Targets.RankedLimit (ENNReal.ofReal p) ∧
      Targets.PointLimit (ENNReal.ofReal p) ENNReal.ofReal_ne_top := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨(exponent_gt_one p hp).le⟩
  exact Fourier.ranked_and_vague _ (exponent_gt_one p hp) ENNReal.ofReal_ne_top

/-- The full joint law, with mutual independence, for any real p > 1
and any finite test family. No limiting random object is supplied by the caller. -/
theorem joint_real (p : ℝ) (hp : 1 < p) (k : ℕ) (f : Fin k → Vague.Test) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨(exponent_gt_one p hp).le⟩
    Targets.Joint (ENNReal.ofReal p) f := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨(exponent_gt_one p hp).le⟩
  exact joint_limit _ (exponent_gt_one p hp) ENNReal.ofReal_ne_top k f

/-- The main and auxiliary propositions used in the claim ledger.
The input types are the ones defined before the limit proofs. -/
theorem verified_targets :
    Targets.EntireLimit ∧ Targets.SmoothLimit ∧ Targets.DerivativeCovariance ∧
    Targets.JointLimit ∧ Estimates.OccupancyLimit ∧ Assembly.LatticeEstimate ∧
    Estimates.DiskApproximation ∧ Estimates.BothLocalEstimates ∧
    Upgrade.PartitionSecondMoments :=
  ⟨entire_limit, smooth_limit, derivative_covariance, joint_limit, occupancy_limit,
    Fourier.local_limit, disk_approximation, Realization.all_local_estimates,
    Observable.partition_second⟩

end Window
