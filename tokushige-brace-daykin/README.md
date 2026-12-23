# The biased Brace–Daykin formula

Let $A$ be a family of subsets of $n$ labels. Suppose that every $r$ members,
with repetition allowed, have a common label, yet each label is absent from
some member. Include the labels independently with probability $p$.

For integers $r ≥ 2$ and $n ≥ r+1$ and real $1/r ≤ p ≤ 1/2$, the largest
probability of drawing a member of $A$ is

$$p^r(r+1-rp).$$

Require at least $r$ of a fixed set of $r+1$ labels to attain this value.
The maximum is constant from $n=r+1$ onwards. Its limit proves
[Tokushige, Conjecture 2 in §6.1, p. 26](https://arxiv.org/pdf/2203.17158v2#page=26).
The [proof outline](informal-proof.md) explains the finite strengthening.
The scope excludes uniqueness, larger biases and the rest of Problem 1.

## Lean statements

[Definitions](Brace/Definitions.lean) uses [EF](EF/Challenge.lean) for the
finite cube, intersections and probability. The [challenge](Challenge.lean)
has five deliberate placeholders. [Solution](Solution.lean) proves or imports
all five independently, with the same types.

| Name in Brace | Result |
| --- | --- |
| half | Cardinality inequality at half bias, proved in [Half](Brace/Half.lean) |
| bound | Upper bound for arbitrary admissible families |
| witness | An attaining omissions family of block size r+1 |
| finite_maximum | Equality for the supremum of attainable masses with zero inserted |
| source_limit | Convergence of the finite maxima as n tends to infinity |

## Earlier results

Tokushige records the Brace–Daykin half endpoint (1971) in Theorem 1,
a neighborhood of half for $r ≥ 8$ in Theorem 2, the three-wise result
in Theorems 3 and 4, and the lower endpoint in Proposition 1.
For $r=2$ the interval consists of half alone. Every pair shares at least
$r-1$ labels. Thus the biased Ahlswede–Khachatrian theorem (Theorem 11 there)
already gives the formula from $1/r$ through $2/(r+2)$.
The uniform results of Balogh–Linz and Frankl–Wang also imply subranges
by lifting to a large uniform layer. See
[Frankl–Wang, Theorems 1.7 and 1.13](https://arxiv.org/pdf/2603.07991v2#page=3).
The latter extends coverage to $2/(\sqrt{4r+1}-1)$ for $r ≥ 47$.

## Provenance

The 78 Lean files under EF/ also appear in our [general cross-intersection package](https://github.com/wispiANt/lean-proofs/tree/90e9dd3d68ce496eb5c167da60a756ea96177bf6/erdos-frankl-cross). [PaperLib](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/SetFamily/WeightedIntersection.lean#L212) proves the biased mass of a family allowing one omission and a [pairwise intersection bound](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/SetFamily/WeightedIntersection.lean#L600). With parameter r−1 this gives the witness mass. The pair bound gives the upper bound at p=1/r since any two members meet in at least r−1 points. [PaperLib’s formal proof](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/SetFamily/TwoShiftIntersection.lean#L317) covers this uniform shadow estimate. Here `Brace.shadowRank` uses an injective enumeration of the family and any set containing its shadow. Taking the image family and shadow depth ℓ−d gives the same bound. The proof here is independent.

The package uses the [Apache 2.0 license](LICENSE) of the
[repository root](https://github.com/wispiANt/lean-proofs).
All bundled modules belong to the solution import graph except Challenge.

| Files | Origin and changes |
| --- | --- |
| Brace/, Challenge.lean and Solution.lean | This development by wispiANt. The incidence and reflected-level proofs adapt our pair comparison work. Split follows the product bijection in EF.Weight. The comparison uses a common random restriction. |
| EF/ | Our general cross-intersection library. Bias, Biased, Optimizers and Shift supply the model weight, the three-wise star estimate and shifts. All dependencies are local to this package apart from Mathlib. |
| EF/Three, Transfer, FourDraw, FourTransfer and LayerControl | Use ThreeWise.theorem2, union_theorem, missing_cube and restricted_density. FourDraw adapts Sampling. |
| EF/Union, Weight, Balance, Prefix, Shadow, Restricted, Reflection, Reversal, Rank, Charge, Deficit, WeightedBall, WeightedSlots, WeightedMoments and WeightedGap | Generalizations of ThreeWise counting, shifting, moment and missing-set arguments. |
| ThreeWise.lean and ThreeWise/ | Unchanged from [the three-wise package](https://github.com/wispiANt/lean-proofs/tree/e73afb895803d761b5b230fe1039de44a3a2f5ce/erdos-frankl-three), Apache 2.0. |
| ThreeWise/Filtration, Sampling and Slice | As detailed in [the original provenance table](https://github.com/wispiANt/lean-proofs/tree/e73afb895803d761b5b230fe1039de44a3a2f5ce/erdos-frankl-three#provenance), these adapt finite averages, avg_insert and mix_psd from [EMC](https://github.com/wispiANt/lean-proofs/tree/a6f66a6b8734f76c9ba1ebd01f55f0ba5c4d55b8/erdos-matching-three/EMC), Apache 2.0. Filtration narrows imports and combines parts of Basic, SwapAvg, MomentsCount, SpectralCore, SpectralK and SpectralRatio. Sampling changes the sampling law. Slice uses unequal layers in the SpectralMixed argument. |
| Lake and Comparator configuration | Adapted from our EF configuration for this library and these five targets, using the [repository format](https://github.com/wispiANt/lean-proofs/tree/38d67714853f76063e81831c9ba1c70c79833a7e/perfect-matching-diameter). Mathlib is a separate Apache 2.0 dependency. |

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

The Lean formalization was independently reviewed by Claude Opus 5.5 and GPT-6.3 Astra.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. Opus reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Astra reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs.

Both reviewers examined the same revision. After those reviews, we updated comments in 13 EF files and made Challenge.lean self-contained by copying the definitions it uses. The five theorem statements and their proofs stayed the same.

## Verify

Use Lean 4.36.0 with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
From the repository root with the package in this folder, run

```sh
(cd tokushige-brace-daykin && lake exe cache get && lake build)
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py tokushige-brace-daykin
scripts/verify-comparator.sh tokushige-brace-daykin
```
