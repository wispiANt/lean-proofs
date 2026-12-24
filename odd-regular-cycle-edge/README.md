# Odd regular graphs: cycle-edge decompositions into at most n − 1 parts

**Theorem.** Let G be a finite simple graph on n ≥ 1 vertices that is (2k+1)-regular for some k ≥ 0. Then the edges of G can be partitioned into at most n − 1 nonempty parts, each a single edge or a 2-regular subgraph, so f_re(G) ≤ n − 1. A 2-regular part may be a disjoint union of cycles and need not span G.

**Source.** This is Conjecture 6.4 of S. Akbari, J. Aloni, A. Beikmohammadi and A. Clow, [*Tight bounds for cycle-edge decompositions and covers*](https://arxiv.org/abs/2509.01901v2), arXiv:2509.01901v2, for every k, including k = 0. Parts of the argument were known before; this is not a claim of priority for them. The paper notes the perfect-matching case; its Theorem 1.3 covers degree 3, and its Theorems 3.1 and 1.5 together imply the degree-5 case. Choi, Kim, Kostochka, Park and West (Graphs and Combinatorics, 2019) give the cubic case. A September 2026 public report on GitHub states the same parity reduction and proves the cubic case; we found it after our proof and did not use it. What this package adds is a uniform proof of the bound on singleton edges for every odd degree and a complete formal proof. See section 6 of [the informal proof](informal-proof.md).

**Proof idea.** For k = 0, the graph is a perfect matching: take all n/2 matching edges as singletons. For k ≥ 1, remove an edge set J in which every vertex has odd degree, keeping each edge of J as a singleton. The even remainder splits into at most k two-regular parts by adapting the paper's Theorem 1.5: Hall's theorem gives a balanced orientation, and a padded regular table splits into k permutations. So it is enough to find such a J with at most n − k − 1 edges. In each component of order m, take a longest path and join its first vertex to its last neighbour along the path; this closes a prefix of the path to a cycle C of length at least 2k+2. Grow C to a spanning set of m edges that can realize every even parity demand in that component. For the all-odd demand, toggling C preserves parity, so the cheaper choice uses at most half the edges of C, saving at least half the cycle length against m: at most m − k − 1 singleton edges per component, hence at most n − k − 1 in all. See [the informal proof](informal-proof.md).

**Files.**
- `Challenge.lean`: the definitions (`CycleEdge.IsTwoRegular`, `CycleEdge.IsCycleEdgeDecomposition`, `CycleEdge.fre`) and the statement `CycleEdge.conjecture_6_4`, with a deliberate proof placeholder.
- `Solution.lean`: the same statement, proved by the library.
- `OddReg.lean` and `OddReg/`: the proof library. `Defs` repeats the Challenge definitions; `Split`, `Projection` and `Orientation` split even edge sets; `Growth`, `Seed` and `Budget` find the odd edge set; `Partition` and `Final` assemble the partition for k ≥ 1; `Main` adds k = 0 and bounds `fre`.

The Lean statement assumes a nonempty vertex type, since the bound n − 1 presumes n ≥ 1. It does not formalize the sharpness of the bound for the complete graph on 2k+2 vertices.

## Verify

From this folder, using the pinned toolchain (`leanprover/lean4:v4.35.0-rc2`, Mathlib tag `v4.35.0-rc2`, commit `065356127b1d`, pinned in `lake-manifest.json`):

```sh
lake exe cache get
lake build
```

The solution theorem `CycleEdge.conjecture_6_4` depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The deliberate `sorry` is confined to `Challenge.lean`. [Comparator](https://github.com/leanprover/comparator), run with `comparator.json`, checks that `Solution.lean` proves exactly the Challenge statement with these axioms and replays the proof with the Lean kernel, NanoDa and con-ron.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

AI review covered the Lean statements and proofs.

No human mathematical review is claimed.

[Repository root](../)
