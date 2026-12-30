# Threshold Prague dimension of two unequal cliques

[Alon, Jin and Sudakov, §4.3, pp. 17–18](https://arxiv.org/pdf/2405.10275v2#page=17)
suggest that every graph on n vertices might have threshold Prague dimension at most ⌈n/2⌉.
The disjoint union of an edge and a four-clique has threshold Prague dimension **four**.
It already exceeds the suggested bound of three.

Assign integer words of any common finite length, allowing repetitions. Distinct vertices
must be adjacent exactly when their words differ in at least t coordinates. The threshold
Prague dimension is the least such t. See the [proof](informal-proof.md).

| Result in Solution.lean | Claim |
|---|---|
| TPD.six | No threshold at most three works on K₂ ⊔ K₄. |
| TPD.four | Threshold four works on K₂ ⊔ K₄ for some word length. The proof uses length four. |
| TPD.family | For every odd m ≥ 3, Kₘ₋₁ ⊔ Kₘ₊₁ admits no threshold at most m. |
| TPD.transfer | For every m ≥ 3, Kₘ₋₁ ⊔ Kₘ₊₁ admits threshold m exactly when a Hadamard matrix of order 2m exists. |

The sign array uses integer entries ±1. Its row and column sets both have size 2m.
The results leave the general maximum and Hadamard existence problem open. Priority is unknown.

## Related work

Alon, Jin and Sudakov prove that two disjoint cliques of equal size m have threshold
Prague dimension m for m ≥ 2. Here deleting a vertex from the larger clique lets us
adapt their coordinate count. Equality forces each varying coordinate to use two symbols.

[TopComb](https://github.com/Florian-Fr/Lean/blob/28cbafa4934645e0352f92cdc64e13b6978e2e89/lib/TopComb/HammingBalls/PointPairs.lean)
formalizes results from the same paper on Hamming balls and pairs of words.
Those results concern intersections of balls and bounds on the number of pairs.
The question here concerns adjacency within and between two cliques.

## Verify

Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Run these commands from the [repository root](https://github.com/wispiANt/lean-proofs).

```sh
(cd threshold-prague && lake exe cache get)
scripts/check-challenge.sh threshold-prague
(cd threshold-prague && lake build)
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py threshold-prague
scripts/verify-comparator.sh threshold-prague
```

Challenge.lean is the self-contained statement with four intentional placeholders.
Solution.lean defines the same objects independently and proves all four statements.

## Provenance

| Files | Origin and changes |
|---|---|
| Challenge.lean, Solution.lean, documentation and metadata | Written for this project under the repository's Apache-2.0 licence. The deletion proof adapts the authors' coordinate comparison for equal cliques. |
| Lake files, toolchain and comparator.json | Same project layout as [perfect-matching-diameter](https://github.com/wispiANt/lean-proofs/tree/7cb22d4e19f3dd7fcb8d4b85130465ec32a0ea66/perfect-matching-diameter), Apache-2.0. Project name and targets changed, no separate library needed. |
| Imported distance | [Mathlib Hamming](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/InformationTheory/Hamming.lean), Apache-2.0, used unchanged. |

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.
