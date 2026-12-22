# Duchi's expected operator norm comparison: PSD counterexamples, classification for orthogonal projections and a sharp four-draw constant for n ≥ 96

## The question

In [*Commentary on “Towards a Noncommutative Arithmetic-Geometric Mean Inequality” by B. Recht and C. Ré*](https://proceedings.mlr.press/v23/duchi12/duchi12.pdf), COLT 2012, *JMLR W&CP* **23**, pp. 11.25–11.27, J. C. Duchi asks on **p. 11.25** “for which (scalar or matrix-valued) functions $f$ can one obtain inequalities of the form (1)” and writes

> As a natural starting point, taking $f$ to be the norm of its arguments’ products,
>
> $$
> f:\mathbb R^{m\times m}\times\cdots\times\mathbb R^{m\times m}\to\mathbb R_+,\qquad (A_1,\ldots,A_k)\mapsto f(A_1,\ldots,A_k)=\lvert\!\lvert\!\lvert A_1 A_2\cdots A_k\rvert\!\rvert\!\rvert\,,\qquad (3)
> $$

In (3), $m$ is the matrix size. Below we use $m=k$ for the number of draws. Substituting (3) into (2) and using nonnegativity gives the following question. For $n>0$ real positive semidefinite (PSD) matrices and $m\le n$, is

$$
D=\mathbb E_{\rm wo}\|A_{i_1}\cdots A_{i_m}\|
\ \le\ W=\mathbb E_{\rm wr}\|A_{i_1}\cdots A_{i_m}\|\,?
$$

No. PSD contractions already violate the inequality for four draws from five labels.

The draws are uniform, without and with replacement respectively. Distinct labels may carry identical matrices. The norm is the operator norm. [Recht and Ré](https://proceedings.mlr.press/v23/recht12/recht12.pdf#page=6), COLT 2012, *JMLR W&CP* **23**, p. 11.6, Conjecture 1 (8), put the operator norm **after** averaging the product. Duchi takes it **before** averaging. Jensen’s inequality bounds each norm of an average by the corresponding average norm. These two bounds alone give no ordering between sampling schemes. [Lai and Lim](https://proceedings.mlr.press/v119/lai20a/lai20a.pdf#page=2), ICML 2020, *PMLR* **119**, PDF p. 2, disproved the Recht–Ré comparison at $m=n=5$.

## Results and prior work

The [statements](Challenge.lean) use finite-dimensional real inner product spaces of arbitrary dimension unless specified otherwise. All names below belong to `Duchi`. See the [informal proof](informal-proof.md) for the constructions and estimates.

* **`psd_short`** proves $D\le W$ through three draws. This theorem and `complex_psd_short` formalize a known operator-norm result for one through three draws and include the empty word. [Israel, Krahmer and Ward (IKW)](https://doi.org/10.1016/j.laa.2015.09.013), *Linear Algebra Appl.* **488** (2016), 1–12, discuss equality for one draw. Their [Proposition 3.2 and Theorem 1.4](https://arxiv.org/pdf/1411.0333v4) prove the two- and three-draw inequalities respectively for complex PSD matrices and every unitarily invariant norm. They also note that the two-draw case follows from Kosaki’s inequality. The proof here uses paired singular vectors for three draws.
* **`projection_classification`** proves that for $n>0$ and $0\le m\le n$, the inequality $D\le W$ holds for every family of orthogonal projections exactly when $m\le3$ or $m=4$ and $n\le7$. The short cases follow from IKW. At $m=n=4$, [Mantra Patel](https://doi.org/10.37648/ijrst.v16i04.003) (2026, Theorem 1, p. 23) proves the comparison for complex PSD matrices of rank at most one with arbitrary nonnegative scales and every unitarily invariant norm. This includes rank-one projections. The projection bounds here and in `complex_positive` allow arbitrary ranks.
* **`proj_negative`** gives equal-rank projections with $W<D$ for $5\le m\le n$ and for $m=4,\ n\ge8$.
* **`psd_negative`** gives PSD contractions with $W<D$ for $5\le m\le n$ and for $m=4,\ n\ge5$. Thus for five through seven labels the four-draw answer changes when projections are replaced by PSD contractions. The results here leave the comparison for arbitrary PSD matrices at $m=n=4$ undecided.

[De Sa](https://proceedings.neurips.cc/paper_files/paper/2020/file/42299f06ee419aa5d9d07798b56779e2-Paper.pdf#page=5), *Random Reshuffling is Not Always Better*, NeurIPS **33** (2020), Section 2.3, p. 5, disproves the universal comparison at $m=n=6$ using equal-rank projections in dimension $2\cdot 6!$. We adapt his permutation direct sum of planar tight-frame projections, using $n!$ real planes. [Zehua Liu](https://arxiv.org/pdf/2611.07649v1#page=6) (2026, pp. 6–8, Theorems 5.3 and 6.1, Corollary 6.3) gives failures for $m=6$ and every $n\ge11$, for each fixed $m\ge6$ and sufficiently large $n$, and an exponentially small ratio $W/D$ along $m=n\to\infty$. Liu’s permutation sum (p. 4, (6)) uses dimension $n\cdot n!$. Both authors use equal-rank projections, which are also PSD contractions. Liu’s Proposition 8.2 (p. 11) gives positive-definite perturbations.

An independent [mxym/math draft](https://github.com/mxym/math/blob/ea6dd93dda8bdeb4490f6b7868b98a2b1ef4fdf9/research/duchi-four-factor-sampling/README.md#L3-L5) dated 18 November 2026 states the entire four-draw PSD contraction range $n\ge5$, with rational entries and dimension 120 at $n=5$. Its README also describes symmetrization with a weighted planar template, the approach used here for four-draw PSD failures. Its statement does not cover orthogonal projections.

The proofs here cover every $5\le m\le n$ for both classes, including $m=5$ and the finite range $m=6$, $7\le n\le10$.

### Best four-draw coefficient

**`sharp_optimum`** proves that for projections and $n\ge96$ the largest universal coefficient in $W\ge C_nD$ is

$$
C_n=\frac{(n)_3}{n^4}(n+2+M),\qquad
M=\min_{0<s\le1/\sqrt2}\left[\frac3t-3+
\frac{a(3/t+3+t)+c/t^2}{s}\right],
$$

where $t=\sqrt{1-s^2}$, $a=1/(n-2)$, $c=1/((n-1)(n-2))$ and $(n)_j=n!/(n-j)!$. The minimum exists and equal-rank projections attain the bound with $D>0$.

[Liu’s Theorem 5.1, p. 5](https://arxiv.org/pdf/2611.07649v1#page=5) gives the general bound $W\ge (n)_mD/n^m$ by retaining only distinct words. Corollary 5.4 (p. 7) shows that its leading exponential rate is sharp for PSD matrices over all dimensions along $m=n$. The [abstract by Zixuan He](https://doi.org/10.5281/zenodo.25143023) reports a refinement of the transition at critical overlap for path projections in this regime. [Georgiev, Gómez-Serrano, Tao and Wagner](https://arxiv.org/pdf/2511.02864#page=56), Problem 6.47 (p. 56), ask for the infimum of $W/D$ over PSD matrices and unitarily invariant norms in fixed dimension.

Here the exact four-draw coefficient for projections in operator norm over all finite dimensions accounts for repetitions. The theorem leaves the optimum for $8\le n<96$ undetermined and makes no minimality claim for 96.

### Other targets

* `allWords` identifies the recursive sum `iid` with the sum over all functions from positions to labels. `distinctWords` gives the shuffle mean `D` as the sum over injections divided by $(n)_m$.
* `projection_iff` identifies `Proj` with Mathlib’s `IsStarProjection`.
* `complex_positive`, `complex_psd_short` and `complex_sharp_lower` transfer the positive projection cases, the known short PSD bound and the sharp lower bound respectively by restriction of scalars. The formal counterexamples and equality witnesses are real.

## Verify

The shared verification scripts are in the [repository root](../).

In `duchi-expected-norm-amgm`, use Lean 4.35.0-rc2 and Mathlib commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`. Run

```sh
lake exe cache get
lake build
```

From the submission repository root containing the verification scripts, run

```sh
scripts/verify-comparator.sh duchi-expected-norm-amgm
```

[Comparator](comparator.json) checks the 11 targets against [Solution.lean](Solution.lean). The deliberate `sorry` placeholders belong to `Challenge.lean`. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Provenance

This package revises the [existing Lean development](https://github.com/wispiANt/lean-proofs/tree/3c9c45236276d1ed277e35fb9083cb11ceba0690/duchi-expected-norm-amgm).

| Files | Provenance |
| --- | --- |
| `Challenge.lean` | Duchi’s question on p. 11.25, (2) with (3), and the statements proved here |
| `Duchi/Base.lean`, `Duchi/Counts.lean`, `Duchi/Sampling.lean` | Ordered sampling and counting identities for Duchi’s two expectations |
| `Duchi/Short.lean` | Operator-norm cases of IKW’s Proposition 3.2 and Theorem 1.4 |
| `Duchi/Blocks.lean` | Mathematical adaptation of De Sa’s permutation direct sum (§2.3) |
| Other `Duchi` modules | Operator estimates, constructions and optimality arguments in the [informal proof](informal-proof.md) |
| `Duchi.lean`, `Solution.lean` | Module entry points |

## Credit

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification. GPT-6.3 Astra led this work. During development, Claude Opus 5.5 checked an earlier Lean formalization against the mathematical statements and documentation. That check was separate from both independent reviews described below.

## Review

The Lean formalization was independently reviewed by Claude Opus 5.5 and GPT-6.3 Astra.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. The version supplied to Opus had the same Lean files and build inputs as this release. The version supplied to Astra had the same Lean files and build inputs as this release.

No human review.
