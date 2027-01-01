# Bounded critical subgraphs one color down

Nešetřil and Rödl asked in Keszthely in 1973 whether sufficiently large k-critical graphs must contain arbitrarily large (k−1)-critical subgraphs. For every fixed k ≥ 5 the answer is **no**, even for 4-connected hosts. Criticality tests all proper subgraphs, including those obtained by edge deletion alone.

[Proof](informal-proof.md) · [Statement](Challenge.lean) · [Solution](Solution.lean)

## The question and earlier results

Jensen and Toft, *Graph Coloring Problems* (1995), §5.6, p. 102, record the question. The available OCR reads “k > 4” but has damaged mathematical symbols. Stiebitz, Schweser and Toft, [*Brooks’ Theorem*](https://doi.org/10.1007/978-3-031-50065-7) (2024), Problem 4.32, p. 196, explicitly ask it for k ≥ 4. They credit Dirac with the question for k = 4. Both books give an affirmative answer in that case and cite Kelly and Kelly and Voss.

Shapira and Thomas, [Corollary 1.3](https://arxiv.org/abs/0908.3169v2), p. 3, give a quantitative result. For integers n,k ≥ 4, every k-critical graph on n vertices has a 3-critical subgraph on at least log n/(200 log k) vertices. For k ≥ 5 the question asks for higher criticality.

Bang-Jensen, Reed, Schacht, Šámal, Toft and Wagner, [“On Six Problems Posed by Jarik Nešetřil”](https://doi.org/10.1007/3-540-33700-8_30) (2006), §5, pp. 622–623, proposed a conditional construction. For k ≥ 5, given a k-critical graph with two edges that lie together in no (k−1)-critical subgraph, they suggested chaining copies by Hajós joins. Their argument leaves the existence of such a pair open.

Here the cut in the chain depends on the coloring. Consider a (k−1)-critical subgraph and color it with k−2 colors after deleting one vertex at a time. Extend each coloring arbitrarily to missing anchors. When two such maps agree on the k−1 anchors and their omissions are far apart in the chain, two anchors must share a color. The chain places that pair between the omissions, where the two colorings can be combined. This argument needs no prescribed pair of obstructing edges. The Lean theorem covers every k ≥ 5. Priority is unknown.

## Verify

Use Lean v4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. From the [repository root](https://github.com/wispiANt/lean-proofs) run

~~~sh
(cd nesetril-rodl-critical && lake exe cache get)
scripts/check-challenge.sh nesetril-rodl-critical
(cd nesetril-rodl-critical && lake build)
scripts/verify-comparator.sh nesetril-rodl-critical
~~~

The independent Challenge contains one intentional statement placeholder. Solution imports only the proof modules. The target is NR.nesetril_rodl. NR.examples supplies the explicit constant.

## Provenance

| Files | Origin and role |
|---|---|
| Critical.lean, Chain.lean, Bound.lean, Connect.lean, Solution.lean | Original proofs using Mathlib graph coloring, connectivity, finite sets and finite Hall marriage. |
| Challenge.lean | Statement definitions copied from Critical.lean and target from Solution.lean. |
| Lake files and comparator.json | Standard project configuration with the pinned Mathlib dependency. |

The project uses the repository's Apache-2.0 license. No external proof source files are vendored.

PaperLib already formalizes the positive-index criticality condition and extraction of a critical subgraph. Extraction alone gives no bound on the orders of all such subgraphs. The [metadata](formalization.yaml) identifies related formal results and their different hypotheses. No code from those projects is used here.

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.
