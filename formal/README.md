# Kernel verification of the partition manuscript

**Partial. Neither main theorem has an end-to-end Lean proof.** The paper is retained as a record of the proposed argument. [Claim-by-claim ledger](../VERIFICATION.md) · [Checked run](checks.txt) · [中文状态说明](../README.zh-CN.md)

## Read the statements before the log

[Model.lean](Window/Model.lean) uses `Nat.Partition n`. Each unordered partition has mass $1/p(n)$. Frequencies are deduplicated before taking powers, the sample mean is subtracted, and the ranked list is sorted in decreasing order and padded with zeros. Index $j$ in a Lean row corresponds to the paper's $j+1$. The arbitrary finite list of occupancy tests lives on the positive open half-line.

[Targets.lean](Window/Targets.lean) specifies weak convergence via all bounded continuous test functions. The analytic space inherits the compact-open topology. For smooth traces the product topology records all derivatives on the same interval. The Brownian law uses continuous paths on the real line restricted to [0,1], origin zero and all real finite Gaussian projections with covariance $\min(s,t)$. The integral is the pointwise mean-square limit of left-step sums. The rank space uses mathlib's $\ell^p$ and the point-measure topology is induced by all compactly supported continuous test integrals. The joint target asks for the three limits together, including a three-event factorization.

A definition whose type is `Prop` names a statement. Its successful elaboration only checks that it is meaningful to Lean. In particular, `EntireLimit`, `JointLimit` and `DiskApproximation` have no unconditional proof in this tree. Every conditional theorem should be read with its full argument list, even when it passes the axiom audit.

## How far the proofs go

- **Brownian derivative moments.** [Covariance.lean](Window/Covariance.lean) proves `Window.derivative_covariance : Window.Targets.DerivativeCovariance`. Given an entire version of the specified stochastic integral, this establishes the mixed expectation and integrability for every pair of real arguments and all natural derivative orders. The [Gaussian projection calculation](Window/Gaussian.lean), [step sums](Window/BrownianSteps.lean) and [mean-square derivative proof](Window/Brownian.lean) are separate checks. The existence of the entire version is still part of T1.
- **Analytic process.** [Upgrade.lean](Window/Upgrade.lean) proves convergence for the actual partition process conditional on an integral version, convergence of the real evaluation vectors on $1,1/2,1/3,\ldots$, and locally uniform bounds on the partition second moments on integer-radius circles. [Disk.lean](Window/Disk.lean), [Montel.lean](Window/Montel.lean) and [Cylinders.lean](Window/Cylinders.lean) prove the tightness and identification steps. The real evaluation limits and partition moment bounds remain inputs.
- **Extremes and conditioning.** [Assembly.lean](Window/Assembly.lean) constructs the point variables in [an explicit countable product model](Window/UnitModel.lean), proves the probability generating product and both displayed order statistics, and proves the centering estimates. Its theorem `ranked_and_vague_of_lattice` gives both marginal convergence results for every real $1<p<\infty$ if [the local Gaussian estimate (2)](Window/Local.lean) holds. The [Fourier argument](Window/Lattice.lean) now discharges that hypothesis on the explicit product space. `Window.Fourier.ranked_and_vague` is unconditional for every admissible exponent. The argument passes through the [exact prefix likelihood identity](Window/PrefixIdentity.lean), [transfer of bin statistics](Window/BinTransfer.lean), and [ranking and weak convergence](Window/RankWeak.lean). The extra analytically unproved assumption in [SizeLower.lean](Window/SizeLower.lean) is only used on a separate, alternative route. It is never introduced as an axiom.
- **Joint limit.** [Estimates.lean](Window/Estimates.lean) states (4) and the missing Gaussian occupancy law. [Targets.lean](Window/Targets.lean) gives the unproved joint statement. Its projections and the implications leading to marginal laws do not establish joint convergence or independence.

## Uniform local limit and conditional transfer

[FourierProduct](Window/FourierProduct.lean) derives the exact characteristic product and its mean from the actual geometric rows. [Series](Window/Series.lean) controls the quadratic and cubic series. [CentralLimit](Window/CentralLimit.lean) gives the centered Gaussian limit. [Damping](Window/Damping.lean) and [Envelope](Window/Envelope.lean) provide full-circle decay and domination after rescaling.

[Fourier inversion](Window/FourierInversion.lean) and [Gaussian inversion](Window/GaussianInversion.lean) reduce the lattice error to an integral of an absolute difference. The lattice site enters only as a phase of modulus one. [Lattice](Window/Lattice.lean) proves that the sum of the two integral errors tends to zero, giving one error function valid at every integer site for both choices of prefix. [Transfer](Window/Transfer.lean) checks the uniform likelihood bound, its mean square convergence to one, the exact prefix identity and conditional localization. This route uses no partition asymptotic from another project.

## Reproduce from source

Use the [pinned toolchain](lean-toolchain) with Lake and Python 3.10 or newer. The [manifest](lake-manifest.json) fixes mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b` and records all transitive revisions. From this directory run

```sh
lean --version
lake exe cache get
lake env python -I -B verify.py
```

The cache command obtains library artifacts. It may be replaced by a normal library build. The verification command uses only the Python standard library. Set `WINDOW_JOBS=1` in the environment to run sequentially. Use a separate checkout or working directory for an isolated run. The verification script prints the exact checked source hashes with line endings normalized to LF.

1. [verify.py](verify.py) compares the actual toolchain and dependency revisions against the pins. It rejects designated escape constructs in the local proof sources and requires every module to be listed by [Window.lean](Window.lean).
2. It compiles each source with warnings treated as errors, writing artifacts into a newly created temporary directory under `.lake`. Pre-existing project objects are excluded from `LEAN_PATH`. The compiled libraries come from the pinned dependencies.
3. [Replay.lean](Replay.lean) loads only external modules into a fresh Lean environment, reads the new local artifacts, and calls `Lean.Environment.replay` to send the project declarations to the kernel. This includes private helpers. The kernel regenerates constructors and recursors and checks their consistency.
4. [Audit.lean](Audit.lean) scans the transitive dependencies of all project logical declarations and prints the dependencies of named theorems with `Lean.collectAxioms`. The only allowed foundations are `propext`, `Classical.choice` and `Quot.sound`. Project-local axioms are rejected. The compiler's internal unsafe code-generation artifacts are outside the proof language. A dependency from a checked proof on an unapproved axiom would still fail the transitive audit.

The counts in the log include generated declarations such as equation lemmas. They are not counts of separate research results. The original [finite Python checks](../check.py) are independent of this process. The script does not rerun them or use them as proofs.
