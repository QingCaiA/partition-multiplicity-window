# Lean proof guide

[Main statements](Window/Targets.lean) · [Theorem 1](Window/TheoremOne.lean) · [Theorem 2](Window/Manuscript.lean) · [Real exponents](Window/Verified.lean) · [Replay log](checks.txt) · [Claim ledger](../VERIFICATION.md)

The entire-function limit, the ranked sequence and point laws, and the joint Gaussian occupancy result have kernel proofs. The two main declarations are `Window.theorem_one` and `Window.theorem_two`. For a single proof term covering the core statements and analytic estimates, see `Window.verified_targets`.

## Read the quantifiers

[Model.lean](Window/Model.lean) uses the finite type `Nat.Partition n`. Each unordered partition has equal weight. The distinct positive counts are formed before the power sum and before ranking. Lean's zero-based row i corresponds to part size i+1. The formulas are total functions of n, with estimates for sufficiently large n, so the conventions at n = 0 and 1 have no effect on convergence.

[Targets.lean](Window/Targets.lean) defines weak convergence by the expectations of **all** bounded continuous real functions. Its topology on entire functions is the subspace topology from compact-open convergence of continuous maps. Each smooth trace stores a sequence of functions on one interval, including order zero, witnessed by one smooth real function. The derivatives are genuine iterated derivatives.

The Brownian model has continuous paths on the real line restricted to [0,1], starts at zero, and has centered normal laws for all finite real linear projections with covariance $\min(s,t)$. The stochastic integral is specified through mean-square limits of step sums. The rank space uses mathlib's extended nonnegative exponent. [Verified.lean](Window/Verified.lean) supplies wrappers taking a real exponent with just $p>1$. A finite test list may contain linearly dependent or repeated tests and the resulting Gaussian covariance can be singular.

In the joint statement a single partition supplies all observables at size n. Independence in the limit means factorization of the probability of three simultaneous measurable events. It does not assert independence among different occupancy tests or among the ordered ranks.

## Where the arguments close

### 1. Conditioning and the lattice estimate

[Conditioning](Window/Conditioning.lean) proves the infinite geometric model gives each fixed-size partition the same conditional mass. [FourierProduct](Window/FourierProduct.lean) proves the finite characteristic products converge to the actual characteristic function for every cutoff. [Series](Window/Series.lean) bounds the second and third order terms by real exponential comparisons. [WeightVariance](Window/WeightVariance.lean) identifies the second order sum with the variance of the random weight.

[CentralLimit](Window/CentralLimit.lean) supplies pointwise Gaussian convergence. [Damping](Window/Damping.lean) and [Envelope](Window/Envelope.lean) give an integrable majorant for the rescaled transforms. [Fourier inversion](Window/FourierInversion.lean) and [Gaussian inversion](Window/GaussianInversion.lean) give the exact two integrals. In their difference, the integer site appears only in a complex phase of modulus one. The resulting integral of the absolute error is therefore a simultaneous bound at all integer sites.

[Lattice](Window/Lattice.lean) adds the two nonnegative error bounds, for the full sum and the tail, to obtain a single vanishing error. [Realization](Window/Realization.lean) transfers this proof to every independent exponential realization. [Transfer](Window/Transfer.lean) derives the bounded likelihood, the squared-mean and conditional localization estimates. The alternative implication from the Hardy–Ramanujan asymptotic in [SizeLower](Window/SizeLower.lean) supplies no assumption to this proof.

### 2. Ranking and the point process

[ExponentialMoments](Window/ExponentialMoments.lean) proves positivity, no ties, summability of powers above one, and divergence at one. [RankTail](Window/RankTail.lean) checks the expected tail estimate in the finite and limiting models. [Vague](Window/Vague.lean) removes repeated values, sorts, controls the tail, and maps the list to a locally finite measure. Vague convergence uses all compactly supported continuous real tests on the positive half-line. [RankWeak](Window/RankWeak.lean) transfers bounded continuous tests to the finite sample. The input to that transfer is now supplied by `Window.Fourier.bin_comparison`. [OrderStatistics](Window/OrderStatistics.lean) and [Assembly](Window/Assembly.lean) give the exact rank formulas.

### 3. Analytic and derivative convergence

The [Schauder construction](Window/SchauderBrownian.lean) provides the driving Brownian motion on an explicit product of Gaussian coordinate spaces. [IntegralVersion](Window/IntegralVersion.lean) uses integration by parts to produce an entire function of the parameter, and checks the mean-square integral condition. [Covariance](Window/Covariance.lean) supplies all derivative mixed moments, including integrability.

The finite partition moment bound follows from [negative covariance](Window/Occupancy.lean) and [the centering transfer](Window/PartitionMoments.lean). [DeletionApprox](Window/DeletionApprox.lean) compares occupied values to the sum with repetitions. [Approx](Window/Approx.lean) estimates the geometric floor and exponent errors. [ErrorField](Window/ErrorField.lean) and [Disk](Window/Disk.lean) put the supremum **inside** the expectation on a closed disk.

[Modes](Window/Modes.lean) proves the characteristic limits. [FiniteLaws](Window/FiniteLaws.lean) treats real evaluations on the actual uniform sample. [Montel](Window/Montel.lean), [Cylinders](Window/Cylinders.lean) and [Upgrade](Window/Upgrade.lean) promote them to functional convergence. [TheoremOne](Window/TheoremOne.lean) supplies all required inputs, including (4). [AuxiliaryFields](Window/AuxiliaryFields.lean) also proves weak convergence of both intermediate entire functions.

### 4. Occupancy covariance and joint independence

[BinCovUniform](Window/BinCovUniform.lean) and [BinCov](Window/BinCov.lean) keep the negative off-diagonal term in (8). The latter passes to integrals using step functions and domination. [Predictable](Window/Predictable.lean) proves the total conditional variance concentrates. [MartingaleSteps](Window/MartingaleSteps.lean) bounds the accumulated Taylor error with exponential compensation. [Stability](Window/Stability.lean) allows an additional phase depending on the early rows. This strengthened characteristic estimate is how the proof obtains independence.

[Blocks](Window/Blocks.lean) approximates the analytic and ranked signals on disjoint row ranges. [Factorization](Window/Factorization.lean) proves that the finite joint Fourier transform differs from the product of the three marginal transforms by a term tending to zero. [JointOccupancy](Window/JointOccupancy.lean) supplies the Gaussian vector limit, and [JointWeak](Window/JointWeak.lean) identifies the joint limit by tightness and separating test functions. [Manuscript](Window/Manuscript.lean) assembles these results and records the continuous mapping consequences, including the point measure and all derivative coordinates.

## Reproduce from source

Use the [pinned toolchain](lean-toolchain) with Lake and Python 3.10 or newer. The [manifest](lake-manifest.json) fixes mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b` and records all transitive revisions. From this directory run

```sh
lean --version
lake exe cache get
lake env python -I -B verify.py
```

The cache command obtains library artifacts. On Windows the recorded run used three parallel compiler processes and two Lean worker threads per process. It may be replaced by a normal library build. The verification command uses only the Python standard library. Set `WINDOW_JOBS=1` in the environment to run sequentially. Use a separate checkout or working directory for an isolated run. The verification script prints the exact checked source hashes with line endings normalized to LF.

1. [verify.py](verify.py) checks the Lean release version and compares the actual dependency revisions against the pins. It rejects designated escape constructs in the local proof sources and requires every module to be listed by [Window.lean](Window.lean).
2. It compiles each source with warnings treated as errors, writing artifacts into a newly created temporary directory under `.lake`. Pre-existing project objects are excluded from `LEAN_PATH`. The compiled libraries come from the pinned dependencies.
3. [Replay.lean](Replay.lean) loads only external modules into a fresh Lean environment, reads the new local artifacts, and calls `Lean.Environment.replay` to send the project declarations to the kernel. This includes private helpers. The kernel regenerates constructors and recursors and checks their consistency.
4. [Audit.lean](Audit.lean) scans the transitive dependencies of all project logical declarations and prints the dependencies of named theorems with `Lean.collectAxioms`. The only allowed foundations are `propext`, `Classical.choice` and `Quot.sound`. Project-local axioms are rejected. The compiler's internal unsafe code-generation artifacts are outside the proof language. A dependency from a checked proof on an unapproved axiom would still fail the transitive audit.

The last part of the audit also supplies closed proof terms for the original target types, prints the public result types and asks Lean to report the axioms of the top-level theorems. The counts in the log include generated declarations such as equation lemmas. They are not counts of separate research results. The original [finite Python checks](../check.py) are independent of this process. The script does not rerun them or use them as proofs.
