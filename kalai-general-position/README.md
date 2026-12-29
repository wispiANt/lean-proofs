# Reay’s dimension bound and Kalai’s cascade inequality in general position

Let $X$ be a finite subset of $\mathbb R^d$. Suppose every subset of $X$
of size **at most** $d+1$ is affinely independent. For $r\ge 1$, let $T_r$
consist of points in the convex hulls of $r$ pairwise disjoint subsets of $X$.
Use Hausdorff dimension for nonempty sets and assign the empty set dimension $-1$.

* **Reay.** For integers $r\ge1$ and $k\ge0$, if
  $|X|\ge(r-1)(d+1)+k+1$, then $T_r$ is nonempty and
  $\dim T_r\ge\min(k,d)$.
* **Kalai.** $\sum_{r=1}^{|X|}\dim T_r\ge0$.

For example, for three distinct points on a line the first locus is an
interval, the second is the middle point, and the third is empty. Their
dimensions add to $1+0-1=0$.

[Challenge.lean](Challenge.lean) gives the definitions and two statement
placeholders for Comparator. [Solution.lean](Solution.lean) proves
`Cascade.reay_general_position` and `Cascade.kalai_general_position`
using the [library](GeneralPosition/). The proof uses one added to each
dimension. An empty locus contributes zero to this shifted sum, and the
target becomes a lower bound of $|X|$. Nonemptiness is explicit in Reay’s
bound because Lean gives the empty set Hausdorff dimension zero.

## Sources and scope

See Bárány and Soberón, [§4.5, Conjectures 4.14 and 4.16, pp. 23–24](https://arxiv.org/abs/1712.06119v2),
for Kalai’s sum and Reay’s dimension question. We use the independence
convention in Roudneff, [p. 733, Conjecture 1.2](https://doi.org/10.1006/eujc.2000.0493).
The hyperplane condition in Bárány and Kalai,
[§5.2, p. 24](https://arxiv.org/abs/2108.08804v2), agrees when there
are at least $d+1$ points. For smaller sets it is vacuous, whereas the
hypothesis here requires the entire set to be affinely independent.
These accounts attribute the questions to Gil Kalai and J. R. Reay.

**The general-position hypothesis matters.** Bárány and Kalai also give
the unrestricted formulation in [§5.1, Conjecture 5.1, p. 23](https://arxiv.org/abs/2108.08804v2).
The separate [kalai-cascade package](https://github.com/wispiANt/lean-proofs/blob/a20b216f3a21956ebabafc118227dd5b3ace5b8e/kalai-cascade/Solution.lean)
refutes it. Its theorem `Cascade.cascade_false` uses 117 points in
dimension 13 with shifted sum at most 116.

The individual bounds imply the sum by arithmetic. We use only that
direction. The converse argument on p. 24 of Bárány and Soberón assumes
the higher loci vanish. Six vertices of a regular hexagon are in general
position in the plane and meet the size formula for $r=2$, $k=2$, yet
the three opposite pairs put the centre in $T_3$.

At $k=0$ the result is Tverberg’s theorem restricted to general position
(Bárány and Soberón, Theorem 1.1, p. 1). Roudneff reports the case $r=2$ and
proves $r=3,4$ in §5, Theorem 5.1. Bárány and Soberón discuss further
cases on p. 24. [Soberón, Theorem 4](https://arxiv.org/abs/2605.21305v2)
proves the sum for finite sets in positive dimension with $\dim T_2\le0$.
A [manuscript on small excess](https://github.com/ship-ship-1/icm-1994-geom-242/tree/4b2d8cbeeb72f52456264e412e9101809b6fd23b)
claims the sum for spanning labelled configurations with $n=d+4$ for $d\ge1$, or
$(d,n)=(3,8),(4,9)$. We have not verified its proof. Priority is unknown.
The related Lean projects listed in [the metadata](formalization.yaml)
include statements of ordinary partition existence. This package
proves that step independently.

The [proof guide](informal-proof.md) follows the geometry, the two
ranges of the numerical argument, and the deduction of the sum. All
witnesses for the finite checks are included in the Lean sources.

## Verify

Use Lean 4.37.1 and [Mathlib v4.37.1](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).
From the [repository root](https://github.com/wispiANt/lean-proofs),
with the verification dependencies from its CI workflow installed, run

```sh
(cd kalai-general-position && lake exe cache get)
scripts/check-challenge.sh kalai-general-position
(cd kalai-general-position && lake build)
python3 -I scripts/axiom-probe.py kalai-general-position
scripts/verify-comparator.sh kalai-general-position
```

The interval modules form an import chain. A first build checks all
1,649 intervals, so it can take considerably longer than an incremental build.

## Provenance

| Files | Origin |
|---|---|
| Challenge.lean and GeneralPosition/Statements.lean | Reuse the definitions from Point through prefixSum in [kalai-cascade/Challenge.lean](https://github.com/wispiANt/lean-proofs/blob/a20b216f3a21956ebabafc118227dd5b3ace5b8e/kalai-cascade/Challenge.lean), Apache-2.0. Added imports, the general-position condition and both bounds. |
| GeneralPosition/Range*.lean and GeneralPosition/Finite.lean | Project-generated interval witnesses and joins. Expand.lean reconstructs arguments for Interval.lean. |
| GeneralPosition/Plans.lean | Project-generated schedules for ranks 7 to 23. |
| Solution.lean and remaining library files | Project proofs under Apache-2.0. The finite-point Tverberg lemma is independent of [AffineTverberg.mainTheorem](https://github.com/savvakumov/AffineTverberg/tree/4848b4a96897d8829b9db3a12e2db34f42d802c3). |
| Lake files and comparator.json | Project configuration, Lake dependency lock and Comparator target inventory. |
| Mathlib imports | [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf), Apache-2.0, imported unchanged. |

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.
