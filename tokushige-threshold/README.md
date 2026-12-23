# The sharp nontrivial three-wise threshold

For integers t ≥ 4 and n ≥ t+3, take 0 < p ≤ 2/(√(4t+9)−1), q = 1−p and L = n−t−1. Give each subset X of n labels weight p^|X| q^(n−|X|). Require every three members, with repetitions allowed, to share at least t labels. Exclude families with a common t-set. The greatest possible total weight is

$$\max\{p^{t+1}(1-q^L)+(t+1)qp^{t+L},\quad p^{t+2}(t+3-(t+2)p)\}.$$

Norihide Tokushige poses [Conjecture 2, p. 10](https://arxiv.org/pdf/2304.13466v3#page=10). The display lacks a separator after R. We read R, F₁ and F₂ as **three separate competitors**. [Version 1, p. 9](https://arxiv.org/pdf/2304.13466v1#page=9) lists three entries with a different first term. [Version 2, p. 10](https://arxiv.org/pdf/2304.13466v2#page=10) introduces R and the same punctuation gap as v3. At t=4, n=10 and p=1/2 the three counts are 36, 64 and 56. Reading the first two masses as a product makes the implication false. F₁ has no common t-set, yet 64/1024 exceeds both 56/1024 and (36/1024)(64/1024).

## Results

All declarations below are in TokThreshold. See [definitions](TokThreshold/Definitions.lean), [statements](Challenge.lean), [proof entry point](Solution.lean) and [argument](informal-proof.md).

* **models** gives both admissibility and weights. R contains sets containing the first t+1 labels and at least one more, together with all co-singletons. Fᵢ allows at most i omissions among the first t+3i labels. F₂ is admissible when n ≥ t+6.
* **maximum** proves the displayed value with attainment. **conjectureTwo** gives containment in a t-star above all three masses for n ≥ t+6. **small** excludes nontrivial examples when t ≤ n < t+3. For n < t the family must be empty, since each member may be chosen three times. The strict mass hypothesis then fails. There is no uniqueness assertion.
* **reflection** and **interpolation** compare increasing pairwise s-intersecting H, including the empty family. For 0 < u ≤ v ≤ 1/2, μᵤ(H)/uˢ is at most both μ₁₋ᵤ(H)/(1−u)ˢ and μᵥ(H)/vˢ.
* **sectionBound** applies for t ≥ 1 and 0 < p ≤ 1/2 to increasing left-shifted nontrivial three-wise t-intersecting families with a pair meeting in t+1. With λ = q/p it bounds μₚ(A)/p^(t+1) by 1+(λ−λ²)x+tλ min(x,p²) for some x ≥ 0.

[Frankl and Wang](https://arxiv.org/abs/2603.07991v2), Theorem 1.13, give a uniform result yielding a range t ≥ 45 and p ≥ 1/(t+2) up to the critical bias by a free-coordinate limit. That limit can lose the finite correction at smaller p. Earlier diagonal star bounds include [Tokushige, Theorem 1](https://arxiv.org/abs/2112.08685v3) for t ≥ 15 and the small cases discussed by Frankl and Wang on p. 25. The bundled EF result covers the intermediate cases too. The shadow argument reproves the estimate credited to Katona in [Ellis, Keller and Lifshitz, Theorem 2.10](https://arxiv.org/abs/1604.02160v4). [PaperLib’s formal proof](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/SetFamily/TwoShiftIntersection.lean#L317) covers this uniform shadow estimate. Here `TokThreshold.shadowRank` uses an injective enumeration of the family and any set containing its shadow. Taking the image family and shadow depth ℓ−d gives the same bound. The proof here is independent.

## Provenance

The 78 Lean files under EF/ also appear in our [general cross-intersection package](https://github.com/wispiANt/lean-proofs/tree/90e9dd3d68ce496eb5c167da60a756ea96177bf6/erdos-frankl-cross). [PaperLib](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/SetFamily/WeightedIntersection.lean#L212) proves the biased mass of a family allowing one omission and a [pairwise intersection bound](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/SetFamily/WeightedIntersection.lean#L600). With parameter t+1 this gives the F₁ mass. The pair bound gives SectionBound with x=0 through p=1/(t+2).

| Files | Origin and changes |
|---|---|
| TokThreshold/, Challenge.lean and Solution.lean | Project work by wispiANt. Core, Split and Section adapt our biased Brace–Daykin proofs to a common intersection of up to t−1 labels. Shadow uses the polynomial incidence argument. |
| EF/ | Our general cross-intersection library. Bias, Biased, Optimizers and Shift supply the model weight, the three-wise star estimate and shifts. All dependencies are local to this package apart from Mathlib. |
| EF/Three, Transfer, FourDraw, FourTransfer and LayerControl | Use ThreeWise.theorem2, union_theorem, missing_cube and restricted_density. FourDraw adapts Sampling. |
| EF/Union, Weight, Balance, Prefix, Shadow, Restricted, Reflection, Reversal, Rank, Charge, Deficit, WeightedBall, WeightedSlots, WeightedMoments and WeightedGap | Generalizations of ThreeWise counting, shifting, moment and missing-set arguments. |
| ThreeWise.lean and ThreeWise/ | Unchanged from [the three-wise package](https://github.com/wispiANt/lean-proofs/tree/e73afb895803d761b5b230fe1039de44a3a2f5ce/erdos-frankl-three), Apache 2.0. |
| ThreeWise/Filtration, Sampling and Slice | As detailed in [the original provenance table](https://github.com/wispiANt/lean-proofs/tree/e73afb895803d761b5b230fe1039de44a3a2f5ce/erdos-frankl-three#provenance), these adapt finite averages, avg_insert and mix_psd from [EMC](https://github.com/wispiANt/lean-proofs/tree/a6f66a6b8734f76c9ba1ebd01f55f0ba5c4d55b8/erdos-matching-three/EMC), Apache 2.0. Filtration narrows imports and combines parts of Basic, SwapAvg, MomentsCount, SpectralCore, SpectralK and SpectralRatio. Sampling changes the sampling law. Slice uses unequal layers in the SpectralMixed argument. |
| Lake and Comparator configuration | Adapted from our EF configuration for this library and these seven targets, using the [repository format](https://github.com/wispiANt/lean-proofs/tree/38d67714853f76063e81831c9ba1c70c79833a7e/perfect-matching-diameter). Mathlib is a separate Apache 2.0 dependency. |

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

The Lean formalization was independently reviewed by Claude Opus 5.5 and GPT-6.3 Astra.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. Opus reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Astra reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs.

Both reviews were separate from development checks. Later revisions updated comments in 13 EF files and made Challenge.lean self-contained by copying the definitions it used. The theorem statements and proofs stayed the same.

## Verify

Use Lean 4.36.0 with Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Run `lake exe cache get` and `lake build` here. Only the seven Challenge statements contain placeholders. The proof uses only propext, Classical.choice and Quot.sound. From the [repository root](https://github.com/wispiANt/lean-proofs) run

```sh
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py tokushige-threshold
scripts/verify-comparator.sh tokushige-threshold
```
