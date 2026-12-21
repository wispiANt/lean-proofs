# Lo–Patel–Yıldız Conjecture 9.2 on edge-disjoint cycle covers of digraphs is false

**Theorem.** Call a digraph on n vertices (no loops, at most one arc per ordered pair, opposite arcs allowed) *covered* by a family of cycles when the cycles are edge-disjoint and every vertex lies on one of them. Then:

- **Conjecture 9.2 is false.** It is not true that for every k ≥ 2, every digraph on n vertices with minimum semi-degree at least n/k is covered by at most k − 1 edge-disjoint cycles.
- **A family of counterexamples.** For every k ≥ 3 and every n ≥ 11 there is a digraph on n vertices with minimum semi-degree at least n/k that no family of edge-disjoint cycles, of any size, covers.
- **A strongly connected counterexample.** There is a strongly connected digraph on 12 vertices with minimum semi-degree 4 = 12/3 that no family of edge-disjoint cycles, of any size, covers.

**Source.** Conjecture 9.2 of A. Lo, V. Patel and M. A. Yıldız, [*Cycle Partitions in Dense Regular Digraphs and Oriented Graphs*](https://doi.org/10.1017/fms.2025.28), Forum Math. Sigma 13 (2025), e79, Section 9.2, p. 30 (the same wording in arXiv:2309.11677 v1 to v3):

> Conjecture 9.2. Let k ∈ N with k ≥ 2. If G is a digraph on n vertices with minimum semi-degree at least n/k, then V(G) can be covered by k − 1 edge-disjoint cycles.

It is the digraph analogue of a conjecture of Enomoto, Kaneko and Tuza for graphs (Combinatorics, Eger 1987, North-Holland 1988, 213–220), which Kouider proved for 2-connected graphs ([J. Graph Theory 18 (1994) 757–776](https://doi.org/10.1002/jgt.3190180802)) and Kouider and Lonc proved in general ([Combinatorica 16 (1996) 407–412](https://doi.org/10.1007/BF01261324)). For each fixed k ≥ 2, the paper's Theorem 1.3 (with α = 1/k) covers every d-regular digraph on sufficiently many vertices with d ≥ n/k by at most n/(d + 1) < k vertex-disjoint cycles, so the conjecture holds for large regular digraphs; the examples here are not regular. For k = 2 the statement holds by Ghouila-Houri's theorem (C. R. Acad. Sci. Paris 251 (1960) 495–497); this is not formalized here.

**What this shows.** The counterexamples are elementary: the conjecture as stated has no connectivity hypothesis, and a vertex that can be entered but never left along a cycle lies on no cycle. Strong connectivity alone does not repair the statement: the 12-vertex example is strongly connected, with vertex connectivity one. The connectivity value is proved informally. An elementary extension (not formalized; [the informal proof](informal-proof.md), Section 3) gives for every t ≥ 1 a counterexample for k = 3 with vertex connectivity t, so no fixed connectivity hypothesis repairs it either. Our literature search found no earlier counterexample; this is not a claim of priority.

**Convention.** Cycles follow the paper's definition (Section 2: a path v₁…v_k plus the arc v_k v₁): with no loops, every cycle has at least two vertices. Kouider and Lonc's theorem for graphs covers with k − 1 "cycles, edges or vertices", so a single vertex counts there. Under that convention the family needs three cycles (a Hamilton cycle of each complete digraph and the extra vertex), so it refutes only k = 3; that variant, and the 12-vertex example under it, are not formalized.

**Proof idea.**

1. *Cut balance.* For any vertex set S, a cycle uses as many arcs entering S as leaving S; summing, so does any family of cycles, counted with multiplicity.
2. *The family.* Split the vertices into a complete digraph A on ⌊(n − 1)/2⌋ vertices, a vertex x and a complete digraph B on the rest, with every arc from A to x and B and from x to B, and none back. The minimum semi-degree is at least n/3 for n ≥ 11. A cover needs an arc out of x, which enters B, but no arc leaves B: this contradicts cut balance.
3. *The strongly connected example.* Two complete digraphs A, B on 5 vertices, two vertices 10 and 11 with arcs from all of A and to all of B, and a single arc 5 → 0 from B back to A. A cover uses two distinct arcs out of 10 and 11, both entering B, while edge-disjointness lets the one arc leaving B appear only once.

See [the informal proof](informal-proof.md).

**Files.**
- `Challenge.lean`: the definitions (digraphs, semi-degree, cycles as arc lists, edge-disjoint covers, strong connectivity, the conjecture) and the three statements, with deliberate proof placeholders.
- `Solution.lean`: the same statements, proved from the library.
- `LPY.lean` and `LPY/`: the proof library. `Defs` repeats the definitions of `Challenge.lean`; `Cut` proves cut balance; `Example` builds the 12-vertex example; `Family` builds the family.

The three Comparator targets, all in the namespace `LPY`:

| Target | Statement |
|---|---|
| `not_conjecture92` | `¬ Conjecture92` |
| `counterexample_family` | for k ≥ 3 and n ≥ 11, some digraph on n vertices with n ≤ k · semi-degree at every vertex has no edge-disjoint cycle cover |
| `strongly_connected_counterexample` | some strongly connected digraph on 12 vertices with 12 ≤ 3 · semi-degree at every vertex has no edge-disjoint cycle cover |

"Minimum semi-degree at least n/k" is written `n ≤ k * semiDegree G v`, exact without rounding. "Covered by k − 1 cycles" is read as at most k − 1 cycles; the counterexamples admit no cover of any size, so the reading does not matter.

## Verify

From this folder, using the pinned toolchain (`leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`, commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`, pinned in `lake-manifest.json`):

```sh
lake exe cache get
lake build
```

The three Solution theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The deliberate `sorry`s are confined to `Challenge.lean`. [Comparator](https://github.com/leanprover/comparator), run with `comparator.json`, checks that `Solution.lean` proves exactly the three Challenge statements with these axioms and replays the proofs with the Lean kernel, NanoDa and con-ron.

**AI disclosure.** Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

A GPT-6.3 Astra orchestrator directed GPT-6.3 Astra agents, and a Claude Opus 5.5 orchestrator directed Claude Opus 5.5 agents; Claude Opus 5.5 also ported and double-checked the package. GPT-6.3 Astra agents found the counterexample and wrote the first Lean proof. Claude Opus 5.5 agents reviewed it (statement fidelity, and an independent exhaustive cycle check of the 12-vertex example in Python), generalized it to every k ≥ 3, added the strong-connectivity proof and wrote the package; Claude Opus 5.5 ported the package to this template and double-checked it (the Lean definitions against the paper, the build, the axioms and Comparator). Reviews: a Claude Opus 5.5 read of the whole Lean proof against the paper and the informal proof (ready; it is not cross-model for the parts Opus agents wrote, the family for every k ≥ 3 and the strong-connectivity proof), and two GPT-6.3 Astra literature reads, whose corrections are applied here. There was no human review. See `formalization.yaml`.

[Repository root](../)
