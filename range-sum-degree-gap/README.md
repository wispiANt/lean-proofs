# A sharp uniform degree gap for polynomials of range sum p

Let $p$ be an odd prime and $m=(p-1)/2$. Write $[a]$ for the representative of $a\in\mathbb F_p$ in $\{0,\ldots,p-1\}$. The range sum of $h$ is the integer $\sum_{x\in\mathbb F_p}[h(x)]$, counting each input once.

Among nonconstant polynomials of range sum $p$, the only ones of degree $m$ are
$$
1+X^m\quad\text{and}\quad (1+X^m)/2
$$
up to $X\mapsto aX+b$ with $a\ne0$. Every other such polynomial has degree at least **$5(p-1)/9$**. This answers the nonconstant version of Problem 5.1. The coefficient is sharp uniformly over odd primes by an example at $19$. In particular degree $m+1$ is impossible for $p>19$.

The **exact eventual proposal** with coefficient $2/3$ fails. At every prime $p=3k+2$ with $k\ge3$, the fibre counts of $x^3+x$ have degree $2k$. Thus
$$
m<2k=\left\lfloor 2(p-1)/3\right\rfloor=2(p-1)/3-2/3.
$$
These primes occur beyond every cutoff.

**This proof leaves two questions unresolved** for nonconstant polynomials of range sum $p$ outside the two families.

* Does $\deg h\ge\lfloor2(p-1)/3\rfloor$ hold for all sufficiently large primes?
* For each fixed $\varepsilon>0$, does $\deg h\ge(2/3-\varepsilon)(p-1)$ hold for all sufficiently large primes depending on $\varepsilon$?

The examples attain the floor. Their degree ratios approach $2/3$ from below.

## Statements and proof

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Mathematical argument with lemma references](informal-proof.md)

The five declarations in the namespace `RangeSumDegreeGap` separate the general conclusions from the explicit examples.

| Declaration | Content and reason for inclusion |
|---|---|
| classification | Both directions of the degree and range-sum characterization for every odd prime. The affine parameters occur explicitly. |
| gap | For nonconstant polynomials of range sum $p$ outside both families, $9\deg h\ge5(p-1)$. |
| sharpness | A specific even polynomial over $\mathbb F_{19}$ of degree ten and range sum nineteen. This fixes the best uniform coefficient. |
| cubic | The actual indicator sum for the cubic fibres, with its integer sum and degree, for each eligible prime. |
| no_cutoff | The quantifier needed for disproof. Every cutoff admits a larger odd prime with a nonexceptional reduced example attaining the floor and violating the rational inequality. |

The degree dichotomy, the shifted power form at equality and the existence of primes in the required residue class are intermediate steps. The classification and gap hold without a degree cap. The classification fixes the degree on both sides, and degrees above $p-1$ already satisfy the gap.

## Context and attribution

### The question and the proposed constant

Gergely Kiss, Ádám Markó, Zoltán Lóránt Nagy and Gábor Somlai, *On polynomials of small range sum*, [arXiv:2311.06136v3, 13 July 2026, p. 27](https://arxiv.org/pdf/2311.06136v3#page=27) and [*Ars Mathematica Contemporanea*, accepted manuscript, 12 July 2026, p. 27](https://amc-journal.eu/index.php/amc/article/download/3884/2259#page=27), [DOI](https://doi.org/10.26493/1855-3974.3884.4ae). The two versions have the same wording. Mathematical typesetting is normalized throughout.

> Problem 5.1. Suppose that $\sum_{x\in\mathbb F_p}[P(x)]=p$ for a polynomial $P$ over $\mathbb F_p$, but $P$ is not an affine translate of either $x^{\frac{p-1}{2}}+1$ or $\frac{p+1}{2}\left(x^{\frac{p-1}{2}}+1\right)$. Does this imply $\deg(P)\ge C\cdot(p-1)$ for some constant $C>\frac12$, independent of $p$?

> We conjecture that for $p$ large enough, this holds even for $C=\frac23$. This would imply the result of Gács concerning the number of determined directions [5].

The nonconstant qualification matters. Read literally, the question admits $P=1$, of range sum $p$ and degree zero. The cubic examples disprove the stronger proposal even after excluding constants.

### Earlier bounds

Gábor Somlai’s [Theorem 1.2 and proof](https://arxiv.org/abs/2212.12823) give the half-degree lower bound with the constant exception. We follow the all-field sum convention of Kiss, Markó, Nagy and Somlai.

Ádám Markó and Gábor Somlai, *Degree gap of polynomials of small range sum*, [arXiv:2409.16437v2, 30 September 2024, p. 2](https://arxiv.org/pdf/2409.16437v2#page=2).

> Theorem 1.1. If $p$ is larger than $32$, then there is no polynomial $f$ of degree $\frac{p+1}{2}$ such that $\sum_{x\in\mathbb F_p} f(x)=p$.

This is the stated cutoff. The proof on p. 8 invokes sufficiently large primes. Our bound independently excludes this degree for $p>19$. Section 4 also gives a small-prime example at $p=11$, where degree six falls below the rational threshold. A single prime cannot settle the eventual question.

Ádám Markó, *New bound on small range sum polynomials of degree $\frac{p-1}{2}$*, [arXiv:2409.03413v1, 5 September 2024, p. 1, abstract](https://arxiv.org/pdf/2409.03413v1#page=1).

> The polynomials of degree $\frac{p-1}{2}$ of range sum $p$ was determined in [1] for large enough primes. We extend this result by reducing the lower bound for the primes to $23$ by introducing a new and elementary way of estimating sums of Legendre symbols.

The [displayed theorem on p. 2 of the same version](https://arxiv.org/pdf/2409.03413v1#page=2) states a degree bound.

> Theorem 1.1. Let $p>23$ be a prime. Assume $f\in\mathbb F_p[x]$ is a polynomial, which defines a function from $\mathbb F_p$ to $\{0,1,\ldots,p-1\}$. Assume that $\sum_{x\in\mathbb F_p} f(x)=p$. Then $\deg(f)\ge\frac{p-1}{2}$.

Here too the lower bound requires nonconstancy. The printed $p>23$ in this theorem and the classification threshold in the independent formalization below refer to different statements.

### Earlier mathematics and the cubic example

Kiss, Markó, Nagy and Somlai [Theorem 1.2, p. 2](https://arxiv.org/pdf/2311.06136v3#page=2) classify equality for $p\ge520219910$.

The polynomial divisibility in the gap argument is related to [Ghidelli, Proposition 4.1 and Lemma 4.2](https://arxiv.org/pdf/1903.03881v1#page=11). Here the cubic example tests the proposed constant. The cubic fibre distribution and the moment method are established, and even the degree follows from published results.

Indeed [Kyureghyan, Li and Pott, Theorem 2.6(3)](https://arxiv.org/pdf/2003.10040v1#page=10) with slope $-1$ give $p-|V|=(p+1)/3$ for $V=\{x^3+x:x\in\mathbb F_p\}$. The [Wan–Shiue–Chen inequality](https://doi.org/10.1090/S0002-9939-1993-1155603-2), as stated in [Mullen–Wan–Wang, equation (4) and Lemma 2.2](https://arxiv.org/pdf/1210.8119v1#page=3), puts the least positive nonzero power-sum index $U$ between $\lceil(p-1)/3\rceil$ and $p-|V|$. For $1\le j<p$, the ideals $(pj)$ and $(p)$ in the $p$-adic integers agree, so their lifted criterion gives this index in the prime field. Both bounds equal $k+1$. The [projection formula following Proposition 1.3 of Kiss, Markó, Nagy and Somlai](https://arxiv.org/pdf/2311.06136v3#page=3), crediting Gács, then gives degree $p-1-U=2k$. The proof here computes the moment directly.

### Related formalization

The independent Google DeepMind formalization of Markó’s result states the forward implication for $p\ge23$ in [Unicity.lean, classification_of_natDegree_eq_half_sub_one](https://github.com/google-deepmind/formal-papers-2024/blob/ddfd8d4fc6153b3db68d4d48a269a10cba85e6a3/arxiv/2409.03413/Papers/arxiv_2409_03413/Unicity.lean#L883). The degree and range-sum lemmas for the four families in [the same file](https://github.com/google-deepmind/formal-papers-2024/blob/ddfd8d4fc6153b3db68d4d48a269a10cba85e6a3/arxiv/2409.03413/Papers/arxiv_2409_03413/Unicity.lean#L312) give the reverse implication for every odd prime. These forms agree with our two affine families because $(aX+b)^m=a^m(X+b/a)^m$ and $a^m$ takes both signs for $a\ne0$. Our forward implication also covers $3,5,7,11,13,17,19$. This comparison uses the source. We did not rebuild the external project or verify its axioms.

### Code provenance

| Files | Origin |
|---|---|
| `Challenge.lean`, `Solution.lean` | Statements and theorem proofs for this project. The five intentional placeholders occur only in Challenge. |
| `RangeSumDegreeGap.lean`, `RangeSumDegreeGap/*.lean` | Project modules using Mathlib. No code from the Google DeepMind development was reused. |
| Lake files, toolchain and comparator configuration | Project configuration with pinned dependencies. |

## Verify

Use `leanprover/lean4:v4.37.0` with Mathlib commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. Run in this folder

```sh
lake exe cache get
lake build
```

Run these checks from the [repository root](https://github.com/wispiANt/lean-proofs).

```sh
python3 -I scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb range-sum-degree-gap/formalization.yaml
python3 -I scripts/axiom-probe.py range-sum-degree-gap
bash scripts/verify-comparator.sh range-sum-degree-gap
```

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

The Lean formalization was independently reviewed by Claude Opus 5.5 and GPT-6.3 Astra.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. The version supplied to Opus had the same Lean files and build inputs as this release. The version supplied to Astra had the same Lean files and build inputs as this release.
