# An odd-hole-free graph that is not perfectly divisible

Chính T. Hoàng asked for such a graph in [Problem 8.2](https://arxiv.org/pdf/1510.02324v3) and conjectured that none exists in [Conjecture 4.1, page 5](https://arxiv.org/pdf/2506.12660v2#page=5). The construction here gives a finite counterexample. Its size is enormous. The proof establishes existence without enumerating the graph.

A perfect graph has equal chromatic and clique numbers on every induced subgraph. Perfect divisibility requires that in each induced subgraph with an edge one can delete a perfect induced subgraph and strictly decrease the clique number. An odd hole is an induced cycle of odd length at least five.

| Declaration | Result |
|---|---|
| `Hoang.strong` | Some finite odd-hole-free graph has an edge and every perfect vertex set leaves a maximum clique intact. |
| `Hoang.counterexample` | Some finite odd-hole-free graph fails perfect divisibility. |

The stronger result takes the whole graph as the obstruction. See the [proof](informal-proof.md) for the ordered stable sets, row construction and clique attachments. Priority is unknown.

## Verify

Use Lean `v4.35.0` and [Mathlib at 56a005855ea17e0b0958f73ec801ae140b0a1679](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). Run these commands in the package folder.

```sh
lake exe cache get
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs), with PyYAML and Bubblewrap installed, run the checks below.

```sh
scripts/check-challenge.sh perfect-divisibility
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py perfect-divisibility
scripts/verify-comparator.sh perfect-divisibility
```

The two placeholders in `Challenge.lean` specify the comparison targets. The proofs in `Solution.lean` import only `PerfectDivisibility.lean`, which supplies the same definitions and all supporting results. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Provenance

| Files | Origin and licence | Use |
|---|---|---|
| Challenge, Solution and PerfectDivisibility Lean files | This project, Apache-2.0 | Original formalization of the counterexample. Hoàng supplied the question. |
| Mathlib imports | [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679), Apache-2.0 | Graphs, finite sets, arithmetic and tactics. Imported unchanged. |
| Lake configuration and comparison targets | This project, Apache-2.0 | Standard library layout. Dependency revisions follow the pinned Mathlib manifest. |

[PaperLib](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Combinatorics/StructuralDecomposition/PerfectGraph.lean) also expresses an odd hole by embedding a cycle graph. The definitions were compared independently. No PaperLib code was imported.

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon. AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development. No human mathematical review is claimed.
