# Small critical graphs containing a prescribed subgraph

Fix an integer k ≥ 4. Suppose a finite simple graph H of positive order n
is a subgraph of some k-critical graph. Then H occurs as an **induced**
subgraph of a k-critical graph on at most **(5k + 13)n** vertices.

Michael Stiebitz asked for a coefficient depending only on k and ordinary
subgraph containment, as recorded by Tommy R. Jensen and Bjarne Toft,
*Graph Coloring Problems* (Wiley, 1995, ISBN 0-471-02865-7), §5.10, p. 104.
The [proof](informal-proof.md) gives the coefficient and preserves nonedges.
Stiebitz, Schweser and Toft restate the question in
[*Brooks’ Theorem: Graph Coloring and Critical Graphs*](https://doi.org/10.1007/978-3-031-50065-7_4)
(Springer, 2024), §4.9, Problem 4.67, p. 224.

The forward implication of Theorem 4.22 on p. 188 gives the necessary
edge-deletion condition. We prove it directly and retain the original host
hypothesis. The distinction matters for isolated vertices. For example,
Kₖ plus an isolated vertex passes every edge-contraction test, yet any host
would contain Kₖ as a proper subgraph and could not be k-critical.

The notes on p. 224 credit Greenwell and Lovász and, independently, Müller
for qualitative work on which subgraphs can occur. They also record that
one can obtain an induced copy without a linear size guarantee. For
(k−2)-colorable H, Toft already obtained an ordinary host of order at most
2n + cₖ. The notes also credit Sachs and Stiebitz with realizing a
(k−1)-colorable H as the subgraph induced by the high-degree vertices
when every edge contraction of H is (k−1)-colorable. These attributions
follow the book. Priority for the general linear bound is unknown.

[Solution.lean](Solution.lean) proves `Stiebitz.linear_host`.
[Challenge.lean](Challenge.lean) states the target independently and contains
the sole intentional placeholder. In both, a k-critical graph has chromatic
number k and admits a (k−1)-coloring after any vertex or edge deletion.
A vertex deletion leaves the color at that vertex irrelevant. An edge deletion
permits a conflict only on the specified unordered pair. All vertex sets in
the statement are finite initial segments. The input and output embeddings
are injections. Problem 4.67 does not specify positive order. The book permits the
empty graph (Remark 1.4, p. 11, and Appendix C.2, p. 554). Taken literally
at order zero, the answer is negative. The empty graph embeds in K₄, yet
a bound of zero cannot accommodate a 4-critical host. The theorem proves
the positive-order assertion, including singletons and edgeless graphs.

## Verify

Use Lean 4.37.1 and [Mathlib at 58f6e1a](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).
From the [repository root](https://github.com/wispiANt/lean-proofs), with
Lake, Python including PyYAML, Ruby and Bubblewrap installed, run

```sh
(cd stiebitz-critical && lake exe cache get)
scripts/check-challenge.sh stiebitz-critical
(cd stiebitz-critical && lake build)
python3 -I scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb stiebitz-critical/formalization.yaml
python3 -I scripts/axiom-probe.py stiebitz-critical
scripts/verify-comparator.sh stiebitz-critical
```

## Provenance

| Material | Contribution |
|---|---|
| All local Lean files and build configuration | Project work. The argument uses the project's two-path construction and a direct finite minimality proof. |
| [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) | Apache-2.0 dependency for simple graphs, finite types, minimal elements and tactics. |
| [PaperLib](https://github.com/google-deepmind/formal-papers/tree/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Combinatorics/SimpleGraph) | Related Apache-2.0 results on critical subgraphs and restoring edges in ChromaticCritical and EdgeCritical. No imports or copied proofs. |
| [CriticalOrder.lean](https://github.com/google-deepmind/formal-papers-2025/blob/2b76adaaed316373e74e4d8467083fc1f8d8b6c7/arxiv/2508.08703/Papers/arxiv_2508_08703/CriticalOrder.lean) | Related results on critical wheels, adding a universal vertex and Hajós joins. No code reuse. |

The repository's Apache-2.0 license applies. No third-party files are vendored.

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development. No human mathematical review is claimed.
