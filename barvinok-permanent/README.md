# A sharp permanent bound at small Frobenius density

Let $A$ be a nonnegative row-stochastic matrix of order $n$ and suppose $G=\sum_{ij}a_{ij}^2\le\gamma$. For $0<s=\gamma/n\le 10^{-9}$ put

$$B(s)=1+\log s+s\log\Gamma(1+1/s).$$

Then $\operatorname{per} A\le\exp(n(B(s)-1))$. If $n=gk$ with integer budget $g=\gamma$ and $k\ge10^9$, the **exact maximum** is

$$\left(\frac{k!}{k^k}\right)^g.$$

Equality holds precisely for $g$ uniform square blocks of order $k$, up to separate permutations of the rows and columns. No optimality is asserted for nonintegral budgets.

## What is proved

[Solution.lean](Solution.lean) proves the following statements in namespace `Barvinok`. [Challenge.lean](Challenge.lean) is the separate statement file for comparison. Its five placeholders have no role in the proofs.

| Declaration | Scope |
|---|---|
| `sharp` | Exponential upper bound, including permanent zero |
| `sharp_log` | Logarithmic form for positive permanent, since Lean sets the real log of zero to zero |
| `exact_maximum` | Upper bound and both directions of the equality criterion when $n=gk$, $k\ge10^9$ |
| `attained` | Feasible witness with budget exactly $g$ and the factorial value for every $k>0$, even outside the range of the upper bound |
| `asymptotic` | For real $\gamma\ge1$, $n\ge\max(10^9\gamma,6\gamma^2)$, the explicit estimate below |

$$\operatorname{per} A\le e^{-n}(2\pi n/\gamma)^{\gamma/2}(1+6\gamma^2/n).$$

For fixed $\gamma$ this gives a relative upper error of order $1/n$. The [question of Alexander Barvinok and Alex Samorodnitsky](https://ems.press/content/serial-article-files/46191#page=73) in Oberwolfach Report 44/2008, §9, pp. 2549–2550 asks for a polynomial factor times $e^{-n}$ in the doubly stochastic case. The lower bound $n!/n^n$ is van der Waerden's theorem, due to Egorychev and Falikman. The Lean theorem gives the upper bound for $n\ge\max(10^9\gamma,6\gamma^2)$. For the finitely many smaller positive dimensions at fixed $\gamma$, each permanent is at most the product of the row sums, which is $1$. Enlarging the constant in the polynomial bound therefore covers those dimensions as well. This last observation is outside the formalization. See the [proof](informal-proof.md) for the argument and the precise role of previous work.

## Attribution and provenance

Nguyen [v1, Proposition 1.1 and §2.1](https://arxiv.org/abs/2612.40351v1) credits Anari and Rezaei with the underlying random-order bound. We adapt the deletion argument of Nguyen §6. [Sra v1](https://hexagonmath.org/2610.00731v1) proves the transformed permanent inequality, its block equality cases, and a Gamma entropy estimate (Theorems 1.1 and 5.4). Our row estimate recovers the marginal Gamma bound by a pairwise calculation.

[Kriebel, Corollary 1, p. 1](https://doi.org/10.5281/zenodo.23430776) proves $\operatorname{per} A\le\exp(-n+e^4G(1+\log n))$ for row-stochastic matrices as a consequence of the Anari–Rezaei bounds. This already gives the polynomial factor asked for at fixed budget. Kriebel also computes the equal-block example on p. 3, showing that the exponent must be at least $g/2$ for integer budget $g$. The upper bound here matches that exponent, gives an explicit error term and proves optimality and uniqueness in the divisible range. [Wu and Peng](https://doi.org/10.5281/zenodo.25764958), §3.7, give a bound involving singular values. Priority for the sharp result is unknown.

[PaperLib](https://github.com/google-deepmind/formal-papers/tree/3277add1c37e23653991faf650d50e8ba22f5312/PaperLib/Combinatorics/MatchingEnumeration) includes a permanent upper bound under entry caps and the Brégman equality criterion for Boolean matrices with positive permanent. A cap of $1/k$ implies the squared budget $n/k$, but a budget of two allows one deterministic row and all other rows uniform. PaperLib also gives the classical lower bound and ingredients for evaluating blocks.
[The formalization of arXiv 2502.12787](https://github.com/google-deepmind/formal-papers-2025/blob/2b76adaaed316373e74e4d8467083fc1f8d8b6c7/arxiv/2502.12787/Papers/arxiv_2502_12787/Theorem1.lean) gives the Boolean maximum and equality cases for $kn$ ones when $n=gk$. Dividing each entry by $k$ gives the corresponding result for matrices with $k$ ones per row. Its [block identity](https://github.com/google-deepmind/formal-papers-2025/blob/2b76adaaed316373e74e4d8467083fc1f8d8b6c7/arxiv/2502.12787/Papers/arxiv_2502_12787/Defs.lean) counts $(k!)^g$ permutations before scaling. The [rounding argument in Q404](https://github.com/OurGoldbachProofs/Our-Proof-Nero/blob/a1eb3a8520dc674a757492d5e851659176be4fae/Counting%20prime%20pyramids/Lean/Weights.lean) gives the sharp capped upper bound by applying it to $kA$. [LatinonEntropy](https://github.com/jtraverso/latinon-entropy-ldp-lean/blob/86429c6fafc19f783f05ae0c5f9b90e2a6d87c0e/PermanentCap.lean) gives a polynomial factor for fixed integer $m$ under the cap $m/n$. See [formalization.yaml](formalization.yaml) for the declarations and further Boolean results. We compared these sources without importing their code or checking their builds.

| Code | Origin and changes |
|---|---|
| Challenge, Solution and the nine proof modules | Written for this project. No vendored proof sources. |
| Lean and Mathlib | Imported dependencies. [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) supplies the permanent, Gamma function, calculus and Stirling estimates. |
| Package layout | Follows the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate) conventions. |

## Verify

Use Lean 4.37.1 and the Mathlib revision above. Run the following from the [repository root](https://github.com/wispiANt/lean-proofs) with the CI dependencies installed.

```sh
(cd barvinok-permanent && lake exe cache get)
scripts/check-challenge.sh barvinok-permanent
(cd barvinok-permanent && lake build)
python3 -I scripts/axiom-probe.py barvinok-permanent
scripts/verify-comparator.sh barvinok-permanent
```

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.
