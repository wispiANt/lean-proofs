# Strong stability for three-wise intersection through the tie

Fix an integer $t\ge4$ and a real bias
$0<p\le p_0(t)=2/(\sqrt{4t+9}-1)$. Give each subset $X$ of $[n]$
mass $p^{|X|}(1-p)^{n-|X|}$ and sum over a family to obtain $\mu_p$.
A star consists of all sets containing a specified $t$-set. The second
model consists of all sets missing at most one point of a specified
$(t+3)$-set. Containment allows equality.

* **Tokushige.triple** gives a $\delta>0$ depending only on $t,p$.
  For every $n\ge t$ and any three families, suppose that every choice
  of one member from each has at least $t$ common points. If
  $\prod_{i=1}^3\mu_p(F_i)>(p^t)^3-\delta$, all three families lie in
  **one common star**, or $p=p_0(t)$ and all three lie in **one common
  second model**.
* **Tokushige.stability** gives an $\varepsilon>0$ depending only on
  $t,p$. For every $n\ge t$, any three-wise $t$-intersecting family
  with $\mu_p(A)>p^t-\varepsilon$ lies in a star or, only at the tie,
  in the second model.
* **Tokushige.strict** gives the same single-family assertion for
  $0<p<p_0(t)$ with only the star conclusion.

Choices may repeat. No shifting, maximality or monotonicity assumption
is imposed on the input. Only the star fits for $t\le n<t+3$.
At $t=4,p=1/2$, a full four-point star and the family taking at least
six points of a fixed seven both have mass $1/16$ when the blocks fit.

See the [definitions](Strong/Challenge.lean), [statements](Challenge.lean),
[proofs](Strong.lean), [solution import](Solution.lean) and [argument](informal-proof.md).

## Questions and prior cases

Norihide Tokushige's [earlier Conjecture 1](https://arxiv.org/abs/2112.08685v3)
(p. 3, models on p. 2) includes the tie. His [later Conjecture 1](https://arxiv.org/abs/2304.13466v3)
(p. 2) has strict bias. Both ask about one family starting at $t=2$.
The later paper gives counterexamples for $t=2,3$ on p. 3 and discusses
$t\ge4$. Its Theorem 5 states a two-model result above
$(1/2+\eta)p^t$ for sufficiently large $t$ depending on $\eta$.
The cross result here strengthens the single-family assertion in the
stated range. The proof uses no Lemma 4 of that paper.

Earlier single-family deductions deserve separate credit.

* At $t=4$ below the tie, P. Frankl's half-bias bound, quoted by
  [Frankl and Wang](https://arxiv.org/abs/2603.07991v2) on p. 25,
  supplies the comparison bias for [Ellis, Keller and Lifshitz](https://arxiv.org/abs/1604.02160v4),
  Theorem 3.1. Applied to the increasing closure, their estimate makes
  mass outside a star arbitrarily small. The full star trace then has
  conditional density above half. Two disjoint tails on that trace
  exclude every outsider.
* For $t\ge15$ through the tie, Tokushige's earlier Theorems 1–2 give
  the equality cases and shifted closeness. Shift with maximal extensions,
  use the fixed mass separation below the tie, and at the tie use high
  density on every legal trace. The disjoint-tail argument below the
  block gives containment. For the reverse steps one can use the later
  paper's one-step Lemmas 2–3 (pp. 4–5) on maximal inputs. Each raw image
  lies inside its next extension. Dimensions too short for the second
  model follow by finiteness.

These deductions concern the diagonal case. The formal argument uses
the bundled product classification and finite section estimates.

## Provenance

The 78 Lean files under EF/ also appear in our [general cross-intersection package](https://github.com/wispiANt/lean-proofs/tree/90e9dd3d68ce496eb5c167da60a756ea96177bf6/erdos-frankl-cross).

| Files | Origin and changes |
|---|---|
| Strong.lean, Strong/, Challenge.lean, Solution.lean | Project work by wispiANt. Module interfaces, square-root import and product inequalities updated for Lean 4.36. |
| EF.lean and EF/ | Our general cross-intersection library, including EF.biased_theorem and EF.optimizers. The package includes their local import closure. |
| EF/Three, Transfer, FourDraw, FourTransfer and LayerControl | Use ThreeWise.theorem2, union_theorem, missing_cube and restricted_density. FourDraw adapts Sampling. |
| EF/Union, Weight, Balance, Prefix, Shadow, Restricted, Reflection, Reversal, Rank, Charge, Deficit, WeightedBall, WeightedSlots, WeightedMoments and WeightedGap | Generalizations of ThreeWise counting, shifting, moment and missing-set arguments. |
| ThreeWise.lean and ThreeWise/ | Unchanged from [the three-wise package](https://github.com/wispiANt/lean-proofs/tree/e73afb895803d761b5b230fe1039de44a3a2f5ce/erdos-frankl-three), Apache 2.0. |
| ThreeWise/Filtration, Sampling and Slice | As detailed in [the original provenance table](https://github.com/wispiANt/lean-proofs/tree/e73afb895803d761b5b230fe1039de44a3a2f5ce/erdos-frankl-three#provenance), these adapt finite averages, avg_insert and mix_psd from [EMC](https://github.com/wispiANt/lean-proofs/tree/a6f66a6b8734f76c9ba1ebd01f55f0ba5c4d55b8/erdos-matching-three/EMC), Apache 2.0. Filtration narrows imports and combines parts of Basic, SwapAvg, MomentsCount, SpectralCore, SpectralK and SpectralRatio. Sampling changes the sampling law. Slice uses unequal layers in the SpectralMixed argument. |
| Lake and Comparator configuration | Adapted from our threshold configuration for this library and these three targets, using the [repository format](https://github.com/wispiANt/lean-proofs/tree/38d67714853f76063e81831c9ba1c70c79833a7e/perfect-matching-diameter). Mathlib is a separate Apache 2.0 dependency. |

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

The Lean formalization was independently reviewed by Claude Opus 5.5 and GPT-6.3 Astra.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. Opus reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Astra reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs.

After both reviews, we corrected comments in 13 EF files and copied the definitions used by the three statements into Challenge.lean so it can compile with Mathlib alone. The statements and proofs are unchanged.

## Verify

Use Lean 4.36.0 with Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Run `lake exe cache get` and `lake build` here. Only the three Challenge statements contain placeholders. The proof uses only propext, Classical.choice and Quot.sound. From the [repository root](https://github.com/wispiANt/lean-proofs) run

```sh
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py tokushige-strong
scripts/verify-comparator.sh tokushige-strong
```
