# A counterexample to Tokushige’s unequal-bias conjecture

Norihide Tokushige conjectures in [A product version of the Erdős–Ko–Rado theorem](https://n-tokushige.github.io/x/product-final-elsart.pdf#page=5), immediately after Theorem 4, that the theorem extends to all bias vectors in the open range specified below. **Three points suffice to exceed its product.** Theorem 4 has stronger hypotheses and is unaffected.

[Challenge.lean](Challenge.lean) states the negation of the universal upper bound. For integers r ≥ 2 and n ≥ t ≥ 1, take 0 < b < 1, r ≥ 1/(1−b), t ≤ (b^(1−r)−b)/(1−b)−r, and 0 < pᵢ < b for each family. Every choice of one subset from each family must have at least t common points. The proposed upper bound on the product of their independent Bernoulli measures is ∏ᵢ pᵢᵗ.

[Solution.lean](Solution.lean) proves `EF.unequal_disproof` using n = r = 3 and t = 2. Its supporting lemma `EF.half_witness` checks another violation for n = 5, r = 3, t = 4 and b = 1/2. See the [calculation](informal-proof.md).

## Earlier work

[Gupta, Mogge, Piga and Schülke, pp. 2–4](https://arxiv.org/pdf/2010.11928v2#page=2) give these families as A(n,a,t) and repeated copies of B(n,a) with a = t+1. Their Theorem 1.4 concerns a sum. Here the product strictly exceeds the proposed star value. We make no priority claim for the construction or the disproof.

[Chang, Liu and Liu, Theorem 1.9](https://arxiv.org/pdf/2607.21589v2#page=6) prove the bound for t = 1. [Wu and Feng, Theorem 1.2](https://arxiv.org/abs/2608.29512v1) cover two families. Both examples here have three families and t ≥ 2. [Shimizu and Tokushige, Theorem 2](https://arxiv.org/pdf/2609.33187v1#page=1) repair the proof of Lemma 1 in the original paper. Their upper bound uses larger factors than the star product and is consistent with these examples.

## Provenance

| Files | Origin and changes |
|---|---|
| Tokushige.lean and Challenge.lean | The project's finite-set definitions for cross intersection and biased weight, specialized to this question. The threshold follows formula (4) on p. 2 directly. The independent challenge contains the sole target stub. |
| Solution.lean | Direct finite proofs by this project. No vendored Lean code. |
| Lake inputs and comparator.json | Standard project configuration adapted to these modules and target. Mathlib is an imported dependency under Apache-2.0. |

[PaperLib](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/SetFamily/CrossIntersectingTuple.lean) states the related t = 1 question. [LeanPool](https://github.com/LeanPool/lean-pool/blob/96742e97fecc6c0ce3a257e8db488125f2a16e85/LeanPool/ErdosMatchingThree/Biased/BiasedMeasure.lean) also defines the finite biased measure. Neither is imported.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.

## Verify

Use Lean v4.36.0 and [Mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). In this folder run `lake exe cache get` and `lake build`. From the [repository root](https://github.com/wispiANt/lean-proofs) run

```sh
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py tokushige-disproof
scripts/verify-comparator.sh tokushige-disproof
```
