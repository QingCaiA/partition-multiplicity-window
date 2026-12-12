# Verification ledger for the research manuscript

**Neither main theorem has passed end-to-end kernel verification.** The word “theorem” below identifies a location in the original manuscript. It does not certify a result. This ledger takes precedence over the original wording.

## Scope and reading order

The baseline is [commit ac132ab](https://github.com/QingCaiA/partition-multiplicity-window/tree/ac132abe0d5ae77606843d6dabe52dd128d350c7). Its [first page](paper/window.pdf) states the results directly, without a separate abstract. We checked the title, scope paragraph, both statements, the six proof sections and both README files. There are no proposed counterexamples. “Uniform” below means equal mass on all unordered partitions of exactly n. Parameter limits are as n tends to infinity.

The two introductions repeat T1–T9 below. The Chinese introduction also cites A4 and R6. The 15-partition example appears in both languages and on page 1. The counts of software comparisons in the READMEs are records of experiments and carry no weight as proofs. Historical attributions and the open-question list are bibliographic claims.

## Claim inventory

Pending means no end-to-end Lean proof. A proved implication or an auxiliary lemma leaves its conclusion pending until all inputs for these partitions are checked.

| ID | Claim and quantifiers | Baseline location | Status |
|---|---|---|---|
| M1 | Distinct positive multiplicities and the power sum, including the worked example 4+4+3+3+1 | p.1, both introductions | Pending |
| T1 | For uniform partitions the centered, normalized random entire function converges in law in the compact-open topology to (1), with the specified real Brownian integral | Theorem 1, both introductions | Pending |
| T2 | Weak convergence in smooth functions on every fixed compact real interval, with all derivative orders jointly | Theorem 1, both introductions | Pending |
| T3 | Mixed derivative covariance for every pair of real arguments and all nonnegative derivative orders | Theorem 1 | Pending |
| T4 | Jointly with T1, the decreasing list of scaled distinct multiplicities padded with zeros converges in law in ℓᵖ for every real 1 < p < ∞ to the decreasing rearrangement of independent Eⱼ/j | Theorem 2, both introductions | Pending |
| T5 | Corresponding random point measures converge in distribution for the vague topology on the open positive half-line | Theorem 2, both introductions | Pending |
| T6 | Joint Gaussian limit for every finite list of real continuous compactly supported occupancy tests, with exact covariance (8) | Theorem 2, §5 | Pending |
| T7 | Joint convergence of the entire function, ranked list and each finite test list, with mutual independence of the three limiting components | Theorem 2, §6, both introductions | Pending |
| T8 | Marginals, derivative and rank projections of those joint limits | pp.1, 4–5 | Pending |
| T9 | Fixed-size conditioning, precise centering and normalization for all the preceding limits | §§1,3,6 | Pending |

### Intermediate arguments and additional distribution formulas

| ID | Claim | Location | Status |
|---|---|---|---|
| C1 | Independent geometric row law from exponentials, finite support almost surely and uniform conditional law | §1 | Pending |
| C2 | Mean, variance, cubic characteristic-function remainder and whole-circle decay for the two row sums | §1 | Pending |
| C3 | Local Gaussian estimate (2) uniform over all integers, with and without the first J rows | §1 | Pending |
| C4 | Bounded likelihood, convergence in squared mean, total variation and centering transfer | §§1,3 | Pending |
| C5 | Localization with error smaller than every power before and after size conditioning | §1 | Pending |
| A1 | Disk supremum bound (3) for random entire functions, weight bound and deletion variance inequality | §2 | Pending |
| A2 | Exact row intensity, its bounds, early duplicate and late uniqueness estimates for centered deletion costs | §2 | Pending |
| A3 | Uniform geometric floor, exponent perturbation and truncation bounds | §3 | Pending |
| A4 | Independent analytic sum approximation (4) on every disk with mean squared error O(1/H) | §§2–3 | Pending |
| A5 | Harmonic Riemann sum (5) for every continuous function on [1/2,1] | §3 | Pending |
| A6 | Covariance and triangular-array central limit theorem for the analytic sum, including degenerate combinations | §3 | Pending |
| A7 | Entire version of the stochastic integral, disk moment bounds, tightness, identification of the limiting law | §3 | Pending |
| R1 | Distinctness, Γ(p+1) moment sum, ℓᵖ summability, finite threshold counts and failure of ℓ¹ almost surely | §4 | Pending |
| R2 | Sorted matching contraction and estimate (6) for every truncation, including the infinite limit | §4 | Pending |
| R3 | Fixed-row convergence, tail approximation, tightness and coupling in probability for ranked lists | §4 | Pending |
| R4 | Continuity from nonnegative decreasing ℓᵖ sequences to vague point measures | §4 | Pending |
| R5 | Infinite generating product (7) for all x > 0 and 0 ≤ s ≤ 1 and extraction for every positive rank | §4 | Pending |
| R6 | Maximum and second largest distribution products, including convergence for every x > 0 | §4, Chinese introduction | Pending |
| O1 | Compact-uniform one- and two-bin asymptotics, covariance sum and kernel (8) | §5 | Pending |
| O2 | Martingale differences, predictable variance concentration, Lindeberg condition and all finite test laws | §5 | Pending |
| J1 | Disk and occupancy deletion errors in §6 for fixed d and H-dependent row cutoffs | §6 | Pending |
| J2 | Disjoint-block independence, joint approximation, truncation and transfer to uniform partitions | §6 | Pending |

An entry that groups several assertions can be closed only when every assertion in that entry is covered. This file is a checklist, not a formal proof.
