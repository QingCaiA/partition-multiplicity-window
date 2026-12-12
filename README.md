# An entire Gaussian limit for distinct multiplicities in random partitions

> **Partial Lean verification. The two main theorems remain incomplete.** The PDF records the original proposed arguments. This repository does not claim a verified resolution of either question.
>
> [Claim ledger](VERIFICATION.md) · [Lean 4 sources and replay guide](formal/README.md) · [Actual kernel and axiom report](formal/checks.txt)

| Checked in Lean | Still required for the stated conclusions |
| --- | --- |
| All-order mixed covariance for an entire version of the Brownian integral, disk and tightness estimates, harmonic sums and derivative transfer | Construction of the limit version, convergence of the real sample laws and the local second-moment bounds for the uniform partitions |
| Independent exponential model, exact conditional uniformity, prefix variance and likelihood identities, ranked tail estimates, order-statistic laws | The joint limit involving the Gaussian fields. The uniform local limit (2) and both rank and point-measure marginal laws are now checked. |
| Formal statement of the joint target and checked projections from it | The Gaussian occupancy limit, three-way joint convergence and mutual independence |


[Research note (PDF)](paper/window.pdf) · [LaTeX source](paper/window.tex) · [Reproduction code](check.py) · [中文说明](README.zh-CN.md)

**Research manuscript · 12 December 2026 · AI-generated with OpenAI Codex · Unrefereed**

In a uniformly chosen partition of an integer, collect the different positive frequencies of its part sizes. How does their weighted sum fluctuate when the exponent varies continuously? How do the largest frequencies behave alongside those fluctuations?

For example, in $4+4+3+3+1$ the frequencies are $2,2,1$. The set of distinct frequencies is $\{1,2\}$, so the weighted sum is $1+2^a$.

## Verified marginal laws

[Equation (2) and the resulting convergence theorems](formal/Window/Lattice.lean) have passed kernel verification. For every finite real $p>1$ the ranked sequence under the uniform partition law converges in distribution in $\ell^p$, and the associated point measures converge in distribution for the vague topology. The proof includes both the full and truncated sums, uniformly over **all** integer lattice sites. These two marginal conclusions no longer depend on an assumed local limit theorem.

## Original research questions

The source is Part III of the [ProveIt research report](https://github.com/VladimirReshetnikov/ProveIt/blob/4163d271d0d7f44df80e3e89b5fca28ea66f0b59/SetTheory/Cardinals/docs/reports/generating-functions-and-asymptotics/oeis-sequence-asymptotics/a373271-distinct-multiplicity-values/article.tex). The report gives a [finite-dimensional Gaussian limit](https://github.com/VladimirReshetnikov/ProveIt/blob/4163d271d0d7f44df80e3e89b5fca28ea66f0b59/SetTheory/Cardinals/docs/reports/generating-functions-and-asymptotics/oeis-sequence-asymptotics/a373271-distinct-multiplicity-values/article.tex#L2446-L2490) and [lists open questions within the report](https://github.com/VladimirReshetnikov/ProveIt/blob/4163d271d0d7f44df80e3e89b5fca28ea66f0b59/SetTheory/Cardinals/docs/reports/generating-functions-and-asymptotics/oeis-sequence-asymptotics/a373271-distinct-multiplicity-values/article.tex#L4476-L4480). The manuscript proposes arguments for two of those questions.

| Question | Scope of the original claims |
| --- | --- |
| [3. Functional convergence](https://github.com/VladimirReshetnikov/ProveIt/blob/4163d271d0d7f44df80e3e89b5fca28ea66f0b59/SetTheory/Cardinals/docs/reports/generating-functions-and-asymptotics/oeis-sequence-asymptotics/a373271-distinct-multiplicity-values/article.tex#L4504-L4512) | The entire random function converges in distribution uniformly on compact sets. This includes joint convergence of derivatives of all fixed orders on bounded real intervals. |
| [5. Largest occupied values](https://github.com/VladimirReshetnikov/ProveIt/blob/4163d271d0d7f44df80e3e89b5fca28ea66f0b59/SetTheory/Cardinals/docs/reports/generating-functions-and-asymptotics/oeis-sequence-asymptotics/a373271-distinct-multiplicity-values/article.tex#L4529-L4537) | The ranked distinct multiplicities converge in distribution in $\ell^p$ for each $1<p<\infty$. Independence remains to be verified between this limit, the critical process and of the Gaussian occupancy statistics for any finite collection of continuous compactly supported tests. |

Let $\mathcal M$ be the set of distinct positive multiplicities, $D_a=\sum_{m\in\mathcal M}m^a$, $t=\pi/\sqrt{6n}$ and $H=\log(1/t)$. The expectation below is under the uniform law on partitions of $n$. The proposed limit in the compact-open topology on entire functions is

$$
\sqrt{\frac{t}{H}} \left(D_{1/2+z/H}-\mathbb E_n D_{1/2+z/H}\right)
\quad\Longrightarrow\quad
\sqrt{1-\frac{\pi}{4}}\int_{1/2}^1 e^{zv}\,dB(v)
$$

where $B$ is a real standard Brownian motion. The manuscript further proposes that the decreasing list of $tm$ for $m\in\mathcal M$ converges to the decreasing rearrangement of $(E_j/j)_{j\ge1}$ for independent mean-one exponentials $E_j$. The ranking and vague marginal laws are checked. Independence in the joint limit is pending.

The proof estimates the mean squared supremum of the error in an independent-row approximation on each complex disk. It then separates three groups of part sizes to prove independence in the limit. The Gaussian kernels, the finite-dimensional results and the maximum law have precedents documented in the paper. The note makes no claim of worldwide priority, and has had no external peer review. The status of the separate Lean verification is recorded above.

## Reproduce the finite numerical checks

Run the following from the repository root with standard Python 3.10 or later. No packages, network access or random seeds are required.

```sh
python -I -B check.py
```

- Direct enumeration and generating products agree on single and pair occupancy counts and the maximum frequency distribution for all 18,453 partitions with total sizes 4 through 28.
- At three parameter values, the field and its first derivative give six variables. The 21 covariance entries for each of 25 sizes give 525 comparisons. The largest absolute difference was about $2.27\times 10^{-13}$ with CPython 3.12.14.
- The program checks integral bounds on the independent-row covariance sums for $H=4,8,12,16,20$. The printed errors compare two approximations to the limiting kernel. They do not give finite-size bounds for uniform partitions.

The checks test the calculations. The seven-page manuscript contains the proposed mathematical arguments.

To rebuild the PDF, run the following with [Tectonic](https://tectonic-typesetting.github.io/). A first build may download standard TeX packages.

```sh
tectonic paper/window.tex
```
