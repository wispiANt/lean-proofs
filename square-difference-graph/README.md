# Induced subgraphs of the square-difference graph with large girth and chromatic number

**Theorem.** Let G be the graph on the integers in which x and y are adjacent when |x − y| = d² for some integer d ≠ 0. For all natural numbers k and g there is a finite set X of integers such that the induced subgraph G[X] has chromatic number greater than k and girth greater than g. One induced subgraph carries both bounds.

**Source.** This proves Conjecture 6.4 of R. Alweiss, [*Monochromatic Sums and Products over ℚ*](https://arxiv.org/abs/2307.08901v6), arXiv:2307.08901v6, p. 14. The conjecture states that the square-difference graph has induced subgraphs of arbitrarily large girth and arbitrarily large chromatic number. The December 2026 search of the sources listed in [formalization.yaml](formalization.yaml) found no earlier proof. We make no priority claim. The density step adapts H. H. Nguyen's theorem on random sets ([*On two-point configurations in a random set*](https://doi.org/10.1515/integ.2009.004), Integers 9 (2009), #A03, 41–45; arXiv:0811.1312v2). Section 9 of [the informal proof](informal-proof.md) compares the arguments and gives clarifications and repairs to the proof of Lemma 2.1 in arXiv:0811.1312v2: the degree normalisation, the eligible choices and the final estimate.

**Proof idea.** Fix k, g ≥ 3 and a sufficiently large even integer t. Put B = t^(2g), N = B² and s = Bt. Sample r = 2ks numbers from {0, …, N − 1}.

1. Sárközy's theorem gives many square differences in every dense subset of an interval. Counting square-difference-free sets through a small subset and its "pool" then shows that more than half of all samples are dense: every s of their elements include two at square distance.
2. A cycle is encoded from its largest vertex. The two edges at that vertex close with a difference of two squares, which has few representations. So an average sample contains at most ks/2 vertex sets of cycles of length at most g.
3. Some dense sample therefore has at most ks such sets. Delete one vertex from each. What remains has at least ks vertices, no cycle of length at most g, and no independent set of size s, so it needs more than k colours.

See [the informal proof](informal-proof.md).

**Files.**
- `Challenge.lean`: the definition `Alweiss.squareGraph` and the statement `Alweiss.conjecture_6_4`, with a deliberate proof placeholder.
- `Solution.lean`: the same statement, proved by the library.
- `SquareDifference.lean` and `SquareDifference/`: the proof library.
  - `Defs` repeats the Challenge definition.
  - `FiniteSarkozy`, `PairCount`, `FreeSetCount` and `DenseMajority` prove that most samples are dense.
  - `SquareFibres`, `SupportCount`, `CycleCoverage` and `CycleBudget` count short cycles.
  - `Selection` and `Deletion` choose the sample and delete vertices.
  - `InducedSubgraph`, `Parameters`, `Bounds` and `Main` assemble the theorem.
- `SquareDifference/Vendor/Sarkozy.lean`: the Furstenberg–Sárközy theorem from [atlas-lean](https://github.com/facebookresearch/atlas-lean) (commit `5d2bbea27beea4c52237341f01ad734ae807f723`). It is copyright Meta Platforms, Inc. and affiliates, under the Apache License 2.0, and is included unchanged. Its license is in `SquareDifference/Vendor/LICENSE` and the attribution notice in `SquareDifference/Vendor/NOTICE`.

The Lean statement quantifies over all natural numbers k and g and uses Mathlib's `chromaticNumber` and extended girth `egirth`, both valued in ℕ∞. An acyclic graph has `egirth = ⊤`. The proof gives a finite witness X of type `Finset ℤ`. This formulation is equivalent to the conjecture. By compactness of finite colorings, a graph with no proper k-coloring has a finite induced subgraph with no proper k-coloring. Passing to that subgraph cannot decrease girth.

## Verify

From this folder, using the pinned toolchain (`leanprover/lean4:v4.35.0-rc2`; Mathlib tag `v4.35.0-rc2`, commit `065356127b1d`, pinned in `lake-manifest.json`):

```sh
lake exe cache get
lake build
```

The solution theorem `Alweiss.conjecture_6_4` has no hypotheses beyond its two natural-number parameters and depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The deliberate `sorry` is confined to `Challenge.lean`. [Comparator](https://github.com/leanprover/comparator), run with `comparator.json`, checks that `Solution.lean` proves exactly the Challenge statement with these axioms. It replays the proof with the Lean kernel, NanoDa and con-ron.

**AI disclosure.** Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification. GPT-6.3 Astra directed the research and developed the counting argument. Claude Opus 5.5 audited the argument, wrote the Lean proof and checked its statement against the paper. See `formalization.yaml`. No human mathematical review was performed.

[Repository root](../)
