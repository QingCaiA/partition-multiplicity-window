# An entire Gaussian limit for distinct multiplicities in random partitions

[Paper (PDF)](paper/window.pdf) · [Lean statements](formal/Window/Targets.lean) · [Proofs](formal/Window/Manuscript.lean) · [Claim ledger](VERIFICATION.md) · [Kernel log](formal/checks.txt) · [中文说明](README.zh-CN.md)

**Lean 4.19.0 verified · AI-generated with OpenAI Codex · 12 December 2026 · Unrefereed**

Choose a partition uniformly among all unordered partitions of $n$. Record how many times each part size occurs and keep every positive count once. For instance, $4+4+3+3+1$ has counts $2,2,1$, giving the set $\mathcal M=\{1,2\}$. This small distinction changes the fluctuation scale of the weighted sum $D_a=\sum_{m\in\mathcal M}m^a$ near $a=1/2$.

Both the analytic process limit and the joint law of the process, ranked multiplicities and occupancy tests have kernel-checked proofs. The [public entry points](formal/Window/Verified.lean) use the original model and target definitions. The [audit](formal/Audit.lean) checks the final proof terms against those propositions. The original definitions of both the sample model and the principal targets are unchanged from [the first formalization](https://github.com/QingCaiA/partition-multiplicity-window/tree/634dbabc417067aa158ccb656548f63e32c73d33/formal/Window).

## The two questions

The starting point was Part III of a [ProveIt research report](https://github.com/VladimirReshetnikov/ProveIt/blob/4163d271d0d7f44df80e3e89b5fca28ea66f0b59/SetTheory/Cardinals/docs/reports/generating-functions-and-asymptotics/oeis-sequence-asymptotics/a373271-distinct-multiplicity-values/article.tex). It proved a limit at [finitely many parameters](https://github.com/VladimirReshetnikov/ProveIt/blob/4163d271d0d7f44df80e3e89b5fca28ea66f0b59/SetTheory/Cardinals/docs/reports/generating-functions-and-asymptotics/oeis-sequence-asymptotics/a373271-distinct-multiplicity-values/article.tex#L2446-L2490) and identified the following questions as open within the report. No claim of worldwide priority is made.

### [Question 3](https://github.com/VladimirReshetnikov/ProveIt/blob/4163d271d0d7f44df80e3e89b5fca28ea66f0b59/SetTheory/Cardinals/docs/reports/generating-functions-and-asymptotics/oeis-sequence-asymptotics/a373271-distinct-multiplicity-values/article.tex#L4504-L4512) · The whole critical curve

Put $t=\pi/\sqrt{6n}$ and $H=\log(1/t)$. In the compact-open topology on entire functions,

$$
\sqrt{\frac{t}{H}} \left(D_{1/2+z/H}-\mathbb E_n D_{1/2+z/H}\right)
\quad\Longrightarrow\quad
\sqrt{1-\frac{\pi}{4}}\int_{1/2}^1 e^{zv}\,dB(v)
$$

where $B$ is a standard real Brownian motion. The law of the entire function controls the joint law of **all derivative orders** on every fixed compact real interval. The [proof of Theorem 1](formal/Window/TheoremOne.lean) supplies the Brownian motion, an entire integral version, and the actual finite population limit.

### [Question 5](https://github.com/VladimirReshetnikov/ProveIt/blob/4163d271d0d7f44df80e3e89b5fca28ea66f0b59/SetTheory/Cardinals/docs/reports/generating-functions-and-asymptotics/oeis-sequence-asymptotics/a373271-distinct-multiplicity-values/article.tex#L4529-L4537) · Extreme multiplicities and independence

For every fixed real $1<p<\infty$, rank the numbers $tm$ for $m\in\mathcal M$ in decreasing order and pad with zeros. The list converges in law in $\ell^p$ to the decreasing rearrangement of $(E_j/j)_{j\ge1}$, where the $E_j$ are independent mean-one exponentials. The corresponding point measures converge in the vague topology on $(0,\infty)$.

The analytic process, the ranked sequence and the centered occupancy statistics converge **jointly**, with three mutually independent limiting components. The occupancy statement covers every finite family of continuous, compactly supported real tests on $(0,\infty)$. The tests within one family generally have nonzero covariance, given by equation (8).

All three finite observables use the **same** uniform partition. [Asymptotic factorization](formal/Window/Factorization.lean) is proved for that sample before [the product limit](formal/Window/JointWeak.lean) is identified. [Theorem 2 and the joint observable corollary](formal/Window/Manuscript.lean) include the joint convergence of the ranks, point measure, analytic function, smooth trace and occupancy vector.

## Recheck the proofs

Use Elan, Git and Python 3.10 or later. Run these commands from the repository root.

```sh
cd formal
lake exe cache get
lake env python -I -B verify.py
```

The [verification guide](formal/README.md) describes dependency pins, clean compilation, a second replay in a fresh kernel environment and the transitive axiom audit. The proof sources do not import the numerical program. The verification establishes the stated Lean propositions. Human peer review and bibliographic priority are separate questions.

## Reproduce the finite numerical checks

Run the following from the repository root with standard Python 3.10 or later. No packages, network access or random seeds are required.

```sh
python -I -B check.py
```

- Direct enumeration and generating products agree on single and pair occupancy counts and the maximum frequency distribution for all 18,453 partitions with total sizes 4 through 28.
- At three parameter values, the field and its first derivative give six variables. The 21 covariance entries for each of 25 sizes give 525 comparisons. The largest absolute difference was about $2.27\times 10^{-13}$ with CPython 3.12.14.
- The program checks integral bounds on the independent-row covariance sums for $H=4,8,12,16,20$. The printed errors compare two approximations to the limiting kernel. They do not give finite-size bounds for uniform partitions.

These are finite computational checks. The [Lean development](formal/Window) contains the proofs. The original [seven-page note](paper/window.pdf) and [LaTeX source](paper/window.tex) are preserved for comparison.

To rebuild the PDF, run the following with [Tectonic](https://tectonic-typesetting.github.io/). A first build may download standard TeX packages.

```sh
tectonic paper/window.tex
```
