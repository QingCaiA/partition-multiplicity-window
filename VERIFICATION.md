# Verification ledger for the research manuscript

**Neither main theorem has passed end-to-end kernel verification.** The word “theorem” below identifies a location in the original manuscript. It does not certify a result. This ledger takes precedence over the original wording.

The following statuses refer to [the Lean sources](formal/Window). The main propositions are defined in [Targets.lean](formal/Window/Targets.lean). Merely defining a proposition does not prove it. The source `Assembly.ranked_and_vague_of_lattice` has the open (2) as an explicit argument. This is a conditional reduction, even when its audit lists only the standard Lean axioms.

[中文公式核验表](VERIFICATION.zh-CN.md)

## Scope and reading order

The baseline is [commit ac132ab](https://github.com/QingCaiA/partition-multiplicity-window/tree/ac132abe0d5ae77606843d6dabe52dd128d350c7). Its [first page](paper/window.pdf) states the results directly, without a separate abstract. We checked the title, scope paragraph, both statements, the six proof sections and both README files. There are no proposed counterexamples. “Uniform” below means equal mass on all unordered partitions of exactly n. Parameter limits are as n tends to infinity.

The two introductions repeat T1–T9 below. The Chinese introduction also cites A4 and R6. The 15-partition example appears in both languages and on page 1. The counts of software comparisons in the READMEs are records of experiments and carry no weight as proofs. Historical attributions and the open-question list are bibliographic claims.

## Claim inventory

Checked means the indicated result has a kernel proof with the stated mathematical hypotheses. Pending means no end-to-end Lean proof. A proved implication or an auxiliary lemma leaves its conclusion pending until all inputs for these partitions are checked.

| ID | Claim and quantifiers | Baseline location | Status |
|---|---|---|---|
| M1 | Distinct positive multiplicities and the power sum, including the worked example 4+4+3+3+1 | p.1, both introductions | **Checked** · `Model.mem_occupied`, `example15_power`, `occupied_bound`, `entire_X`, `real_on_axis`, `sum_X_zero`, `sum_U_zero`. |
| T1 | For uniform partitions the centered, normalized random entire function converges in law in the compact-open topology to (1), with the specified real Brownian integral | Theorem 1, both introductions | **Pending** · `Targets.EntireLimit`. `Upgrade.entire_of_realSamples` requires an entire integral model, the real sample limits and bounds on the actual finite partition moments. |
| T2 | Weak convergence in smooth functions on every fixed compact real interval, with all derivative orders jointly | Theorem 1, both introductions | **Conditional** · `Targets.smooth_of_entire` and `Derivatives.tendsto_interval_iff` cover all orders and intervals. The input T1 remains open. |
| T3 | Mixed derivative covariance for every pair of real arguments and all nonnegative derivative orders | Theorem 1 | **Checked** · `Window.derivative_covariance` proves `Targets.DerivativeCovariance` for any entire real-on-real version of the stipulated Brownian integral, including integrability. It does not assert existence of that version. |
| T4 | Jointly with T1, the decreasing list of scaled distinct multiplicities padded with zeros converges in law in ℓᵖ for every real 1 < p < ∞ to the decreasing rearrangement of independent Eⱼ/j | Theorem 2, both introductions | **Pending** · `Assembly.ranked_and_vague_of_lattice` reduces the marginal ranking assertion to (2) in the concrete model. Joint convergence with T1 still requires T7. |
| T5 | Corresponding random point measures converge in distribution for the vague topology on the open positive half-line | Theorem 2, both introductions | **Conditional** · `Targets.points_of_ranked` and `Assembly.ranked_and_vague_of_lattice`. The marginal weak law requires (2) in this route. |
| T6 | Joint Gaussian limit for every finite list of real continuous compactly supported occupancy tests, with exact covariance (8) | Theorem 2, §5 | **Pending** · `Estimates.OccupancyLimit` specifies every finite list. `Estimates.occupancy_of_joint` proves only the projection from T7. |
| T7 | Joint convergence of the entire function, ranked list and each finite test list, with mutual independence of the three limiting components | Theorem 2, §6, both introductions | **Pending** · `Targets.JointLimit` specifies the three-way product law and joint weak convergence for the same sample partitions. No proof of the full joint assertion. |
| T8 | Marginals, derivative and rank projections of those joint limits | pp.1, 4–5 | **Conditional** · `Targets.Joint.entire`, `Targets.Joint.ranked`, `Targets.Weak.map`, `Targets.smooth_of_entire`. These implications require their inputs. |
| T9 | Fixed-size conditioning, precise centering and normalization for all the preceding limits | §§1,3,6 | **Partial** · the finite model, mean and shift are checked. The uniform probability transfer still requires the lattice estimate. The other Gaussian limit inputs are missing. |

### Intermediate arguments and additional distribution formulas

| ID | Claim | Location | Status |
|---|---|---|---|
| C1 | Independent geometric row law from exponentials, finite support almost surely and uniform conditional law | §1 | **Checked** · `UnitModel.unit_rows`, `Conditioning.row_independent`, `row_mass`, `finite_rows`, `atom_mass`, `sizeEvent_iff`, `conditional_uniform`. Row i in Lean corresponds to part i+1. |
| C2 | Mean, variance, cubic characteristic-function remainder and whole-circle decay for the two row sums | §1 | **Partial** · `GeometricMean.expectation_bounds`, `PrefixVariance.front_variance_le`, `Assembly.small_shift`. The full variance asymptotic, characteristic-function expansion and frequency bounds are outstanding. |
| C3 | Local Gaussian estimate (2) uniform over all integers, with and without the first J rows | §1 | **Pending** · `Local.LocalLimit` and `Assembly.LatticeEstimate` state the mass estimate for every integer, with a common vanishing error for the two sums. |
| C4 | Bounded likelihood, convergence in squared mean, total variation and centering transfer | §§1,3 | **Conditional** · `Local.likelihood_convergence`, `Likelihood.change_of_mean`, `BinTransfer.prefix_identity` and `Assembly.bin_comparison_of_lattice`. The last requires (2). |
| C5 | Localization with error smaller than every power before and after size conditioning | §1 | **Partial** · `Localization.localization_limit` is checked before conditioning. `localization_given_size` needs a size probability lower bound. `Local.mass_lower` uses (2) and the verified small shift. `SizeLower.conditional_localization_of_HR` is an alternative implication with an explicit unproved premise. |
| A1 | Disk supremum bound (3) for random entire functions, weight bound and deletion variance inequality | §2 | **Partial** · `Disk.disk_second_moment` proves (3) with an arbitrary finite uniform pointwise bound and `random_disk_bound` proves a stronger circle estimate. The general deletion variance and moving-weight arguments remain open. |
| A2 | Exact row intensity, its bounds, early duplicate and late uniqueness estimates for centered deletion costs | §2 | **Partial** · `Localization.intensity`, `intensity_le`, `prefix_intensity_le` are checked. The variance bounds for the duplicate and unique contributions remain open. |
| A3 | Uniform geometric floor, exponent perturbation and truncation bounds | §3 | **Pending** · floor rounding is checked for the rank process. The centered analytic power estimates are separate and remain open. |
| A4 | Independent analytic sum approximation (4) on every disk with mean squared error O(1/H) | §§2–3 | **Pending** · `Estimates.DiskApproximation` specifies (4) with the actual cutoff, geometric model and supremum inside the expectation. |
| A5 | Harmonic Riemann sum (5) for every continuous function on [1/2,1] | §3 | **Checked** · `Harmonic.tendsto_logSum` and `Kernel.partition_logSum` for continuous tests, including complex targets and the paper scale. |
| A6 | Covariance and triangular-array central limit theorem for the analytic sum, including degenerate combinations | §3 | **Partial** · `Kernel.derivative_covariance_limit` checks the deterministic covariance sums. The triangular array convergence in distribution is open. |
| A7 | Entire version of the stochastic integral, disk moment bounds, tightness, identification of the limiting law | §3 | **Partial** · `Montel.tight_of_second_moments`, `Cylinders.weak_of_tight_of_samples`, `Upgrade.partition_weak`. Constructing the entire stochastic integral and verifying sample laws and the partition moment bounds remain open. |
| R1 | Distinctness, Γ(p+1) moment sum, ℓᵖ summability, finite threshold counts and failure of ℓ¹ almost surely | §4 | **Checked** · `Extremes.positive_ae`, `no_ties`, `finite_above`, `lp_ae`, `expected_p_sum`, `expected_p_tail`, `not_l1_ae`, `diverges_ae`. The last uses a Laplace calculation. |
| R2 | Sorted matching contraction and estimate (6) for every truncation, including the infinite limit | §4 | **Checked for (6)** · `RankTail.rank_gap`, `rounded_tail`, `expected_rounded_tail`, `expected_limit_tail`, `cost_eq_norm`. These establish the needed inequality directly. The proof does not use a general optimal matching theorem for arbitrary lists. |
| R3 | Fixed-row convergence, tail approximation, tightness and coupling in probability for ranked lists | §4 | **Checked for the independent-row model** · `Vague.coupled_ranked_limit`, `RankTail.expected_rounded_tail_vanishes`, `expected_limit_tail_vanishes`, `RankTransfer.sorted_perm`. The uniform partition claim is T4. |
| R4 | Continuity from nonnegative decreasing ℓᵖ sequences to vague point measures | §4 | **Checked** · `Vague.continuous_points`, `responses_points`, `points_ranked`, `tendsto_laws`. The topology uses every compactly supported continuous real test on the open positive ray. |
| R5 | Infinite generating product (7) for all x > 0 and 0 ≤ s ≤ 1 and extraction for every positive rank | §4 | **Checked** · `Assembly.generating_product`, `Extremes.pgf_coefficients`, `OrderStatistics.cdf` for every rank. Index zero is the maximum. |
| R6 | Maximum and second largest distribution products, including convergence for every x > 0 | §4, Chinese introduction | **Checked** · `Assembly.maximum`, `Assembly.second_largest` directly evaluate the sorted variables on `UnitModel.μ` for every positive threshold. |
| O1 | Compact-uniform one- and two-bin asymptotics, covariance sum and kernel (8) | §5 | **Pending** · `Targets.kernel` defines (8). Its derivation as an occupancy covariance limit remains open. |
| O2 | Martingale differences, predictable variance concentration, Lindeberg condition and all finite test laws | §5 | **Pending** · the martingale calculation and the finite-test Gaussian limit have no kernel proof here. |
| J1 | Disk and occupancy deletion errors in §6 for fixed d and H-dependent row cutoffs | §6 | **Pending** · the two disjoint-block deletion estimates have no kernel proof here. |
| J2 | Disjoint-block independence, joint approximation, truncation and transfer to uniform partitions | §6 | **Partial** · analytic and ranking projections and conditioning reductions are checked. The full block approximation, mutual independence and joint limit remain open. |

An entry that groups several assertions can be closed only when every assertion in that entry is covered. See the [Lean guide](formal/README.md) and [recorded kernel replay](formal/checks.txt). Short names in the tables are relative to the `Window` namespace.
