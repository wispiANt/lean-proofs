# Sampling bias for unlabelled planar order types

Draw $n$ points independently from a Borel probability measure $\mu$ on the plane that gives every line mass zero. For every $n\ge 2^{88}$, there are two distinct realizable order types $T,U$ of size $n$ whose sampling probabilities satisfy

$$
p_\mu(T) > n^{n/30} p_\mu(U) \ge 2^n p_\mu(U).
$$

The measure can vary with $n$. The pair can depend on both. We forget labels by allowing every bijection that preserves the orientation of each ordered triple. The smaller probability may be zero. This comparison of two extremes leaves open how the mass is distributed among typical types.

## The question

[Xavier Goaoc’s question](https://ems.press/content/serial-article-files/46683#page=64) in *Discrete Geometry*, Oberwolfach Report 19/2017, printed p. 1198, item 6, asks for a factor $c^n$ with $c>0$ and leaves $n$ free. For $n>0$ and $0<c<1$, one can take the same type twice if repetition is allowed. Some type has positive probability because the finitely many types exhaust the sample space up to a null set. We interpret exponential bias as requiring $c>1$ uniformly for all sufficiently large $n$. Our stronger bound gives $c=2$ as a corollary for every $n\ge 2^{88}$. At three points there is only one unlabelled simple type, so two distinct witnesses cannot exist for every positive size. We make no claim that the cutoff or exponent is optimal. Priority is unknown.

The question cites a six-point comparison with factor $1.8$. For definitions and context see X. Goaoc, A. Hubard, R. de Joannis de Verclos, J.-S. Sereni and J. Volec, [*Limits of Order Types*, SoCG 2015, pp. 301–302](https://drops.dagstuhl.de/storage/00lipics/lipics-vol034-socg2015/LIPIcs.SOCG.2015.300/LIPIcs.SOCG.2015.300.pdf#page=2). Their Proposition 2 prints a factor $1.8208$ followed by a strict positivity requirement on the smaller mass. [Proposition 2 of the expanded version, p. 3](https://arxiv.org/pdf/1811.02236v1#page=3), omits that requirement, as does the question. The distinction matters. Uniform arclength on a circle gives each line mass zero and yields the convex type almost surely.

[Devillers, Duchon, Glisse and Goaoc](https://arxiv.org/abs/1812.08525v3) discuss sampling bias and conjecture concentration for the square (p. 2). [Goaoc and Welzl](https://arxiv.org/abs/2003.08456v3) prove concentration for several laws, including uniform sampling in a convex polygon and Gaussian sampling (Theorem 1.1). Concentration concerns the total mass carried by a vanishing fraction of the types. A comparison of two extreme probabilities alone does not settle it.

## Proof and files

Two labelled configurations share a collection of anchors. Compare the number of ways to extend two copies of the same configuration with the number of ways to extend one of each. A determinant encoding bounds the first count. Small displacements of points on a cubic curve give many distinct extensions in the second. Conditional independence over the anchors converts the counting imbalance into a probability inequality. Finally, each unlabelled type has between $n!/n$ and $n!$ distinct labellings. See the [proof](informal-proof.md) and [formalization metadata](formalization.yaml).

[Challenge.lean](Challenge.lean) gives standalone definitions and four deliberate proof placeholders. [Solution.lean](Solution.lean) imports the proof library and completes the two gap theorems. All four targets belong to the namespace `OrderGap`.

| Comparator target | Scope | Proved in |
|---|---|---|
| `measurable_orbit` | The matching event for any drawing is Borel measurable, at every size. | [OrderCore.lean](OrderCore.lean) |
| `ae_simple` | Under the stated measure hypothesis, all points are distinct and no three are collinear almost surely, at every size. | [OrderCore.lean](OrderCore.lean) |
| `unlabelled_gap` | The strict comparison with factor $n^{n/30}$ for $n\ge 2^{88}$. | [Solution.lean](Solution.lean) |
| `exponential_gap` | The strict comparison with factor $2^n$ in the same range. | [Solution.lean](Solution.lean) |

[Equal.lean](Equal.lean) bounds the number of extensions with identical restrictions. [Perturb.lean](Perturb.lean) and [Anchors.lean](Anchors.lean) construct the configurations. [Mixed.lean](Mixed.lean) counts mixed extensions.

[Extra.lean](Extra.lean) builds separately and imports Solution. Its `reversal_gap` allows simultaneous reversal of all orientations by identifying each orbit with its mirror. Its `limit_gap` gives the $n^{n/30}$ comparison for limits of oriented type densities from uniform samples without replacement on simple finite drawings of sizes tending to infinity. For this result it suffices that all size-$n$ orbit densities converge. These two extensions lie outside the comparator target list.

## Verify

Use Lean `v4.36.0` and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` as pinned. In this folder run

```sh
lake exe cache get
../scripts/check-challenge.sh .
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs), with the dependencies in its CI workflow, run

```sh
ruby scripts/validate-formalization.rb goaoc-order/formalization.yaml
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py goaoc-order
scripts/verify-comparator.sh goaoc-order
```

The comparator checks the four statements and requests replay with the Lean kernel, NanoDa and con-ron. The four proofs and the two extensions use only `propext`, `Classical.choice` and `Quot.sound`.

## Provenance

| Files | Source and changes | License |
|---|---|---|
| All eight Lean files, README, informal proof and metadata | Project work by wispiANt. The proofs use [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) unchanged as a dependency. | Apache-2.0 |
| `lake-manifest.json` and `lean-toolchain` | [Kiraly project](https://github.com/wispiANt/lean-proofs/tree/1ada99238495910191b7423bcb0954b878486483/kiraly) with the Lake package name changed to `OrderGap`. Same toolchain and dependency pins. | Apache-2.0 |
| `lakefile.toml`, `.gitignore` and `comparator.json` | Project configuration following the [repository layout](https://github.com/wispiANt/lean-proofs/tree/1ada99238495910191b7423bcb0954b878486483/perfect-matching-diameter), with local module roots, Extra and the four target names. | Apache-2.0 |

The [repository license](https://github.com/wispiANt/lean-proofs/blob/1ada99238495910191b7423bcb0954b878486483/LICENSE) applies. PaperLib’s [orientationDet_ne_zero_iff_affineIndependent](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Geometry/Euclidean/OrderType/Defs.lean#L188) relates nonzero determinants to affine independence. This package uses its own planar determinant throughout, with no PaperLib import or code reuse.

Jaaaayden’s [projective rigidity proof](https://github.com/1337isnot1337/solved-conjectures/blob/44d6dbfb905edabeaafdda87836f839a2bfc1d35/integrations/mission-proofs/projective_equivalence.lean#L472) proves almost sure general position for an infinite independent sample and measurability of labelled orientation data. Restriction to finitely many coordinates gives general position here, and a finite union over permutations gives the corresponding unlabelled event. PaperLib also proves [general position for uniform box samples](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Probability/StochasticGeometry/EuclideanTour/RectangleNice.lean#L440). We prove both sampling facts directly, with no code reuse from these developments.

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.
