# Embedding trees across disjoint shores

Let a tree have prescribed shores of sizes a and b, both positive. Suppose a finite simple bipartite graph on X and Y has more than (a−1)|Y| edges. If every vertex in X has at least b neighbours, the tree embeds with its a rows in X and b columns in Y.

| Target | Content |
|---|---|
| `Shore.embed` | The theorem above, including trees with column leaves. |
| `Shore.liu` | The [question of Mingchang Liu](https://hexagonmath.org/pdf/2612.05425v1#page=14), §8, with minimum row degree 2a−1, b ≥ 2 and every target column degree at least two. |
| `Shore.sharp` | For a ≥ 1 and b ≥ 2, the complete relation on a rows and b−1 columns passes the strict edge test at degree b−1 but has too few columns. Liu gives this obstruction. |

The relation counts each pair once. Separate injections represent the two shores. Extra host edges are allowed. The proof gives no assertion about a label shared between roles or the Loebl–Komlós–Sós conjecture.

[The proof](informal-proof.md) counts row orders and uses exterior products to detect collisions of column labels. It adapts the reversal in the proof of [Riordan and Scott, Theorem 7](https://arxiv.org/pdf/2609.15893v3#page=4). Priority of the stronger assertion is unknown.

## Related results

For each eligible tree with b ≥ 2, the least sufficient row degree is b. The upper bound follows from `Shore.embed`, and Liu’s example rules out b−1 for every such tree. Liu’s [Theorem 1.5](https://hexagonmath.org/pdf/2612.05425v1#page=3) already covers the question at degree 2a−1 when at least b−1 rows are leaves. With m nonleaf rows and row bound K, the sufficient product condition there is K(a−m) ≥ 2(b−1)(a−1).

[Waite and Aydin, Proposition 5.4](https://arxiv.org/pdf/2607.29579v2#page=10) give a prescribed placement under the stronger edge bound e > (a−1)|Y| + (b−1)(|X|−a+1) for |X| ≥ a−1 and |Y| ≥ b−1, without requiring a row minimum.

Earlier Lean statements cover embeddings with minimum degrees on both shores and the tree degree sum used to deduce `Shore.liu`. The [metadata](formalization.yaml) identifies the declarations and their hypotheses. These comparisons are based on source inspection. Formal priority is unknown.

## Provenance

| Files | Origin |
|---|---|
| Challenge.lean | Independent statement with three intentional proof stubs. |
| Solution.lean, Reduction.lean and the other Lean modules | Written for this argument. The [Erdős 548 Lean proof](https://github.com/tadamcz/erdos548/tree/4d1fc53e731c1bf68538543c47634ee761459ee9) also counts orders, using marked words for ordinary graphs. No third-party proof files were copied or adapted. |
| Imports | [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), Apache-2.0, supplies graph, exterior algebra, determinant and counting results. |
| Lake configuration and comparator.json | Project-specific targets and imports. Lake resolved the manifest. LICENSE is the Apache-2.0 repository licence. |

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development. No human mathematical review is claimed.

## Verify

Use Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. In this directory run

```sh
lake exe cache get
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs/tree/1ada99238495910191b7423bcb0954b878486483) on Linux with Python, PyYAML, Ruby and Bubblewrap run

```sh
python3 -I scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb disjoint-trees/formalization.yaml
scripts/check-challenge.sh disjoint-trees
python3 -I scripts/axiom-probe.py disjoint-trees
scripts/verify-comparator.sh disjoint-trees
```
