# The size threshold for orientations of diameter three: m(n,3) = C(n-2,2)+4 for n >= 10000 (Boriboon–Kittipassorn Conjecture 4 fails at d = 3)

**Theorem.** Let m(n,3) be the least m such that every bridgeless (connected, no bridge) graph of order n and size at least m has an orientation of diameter at most three. Then

- **Threshold.** m(n,3) = C(n−2,2) + 4 = C(n−3,2) + n + 1 for every n ≥ 10000.
- **Lower bound.** For every n ≥ 5 there is a bridgeless graph of order n and size C(n−2,2) + 3 with no orientation of diameter at most three, so m(n,3) ≥ C(n−2,2) + 4.

The cutoff 10000 is sufficient for the proof, not optimal. The formula does not hold for every n: at n = 5 the paper's Theorems 2 and 3 give m(5,3) = 8, while C(3,2) + 4 = 7.

**Source.** S. Boriboon and T. Kittipassorn, *A Size Condition for Small Diameter Orientable Graphs*, [arXiv:2508.17569v1](https://arxiv.org/abs/2508.17569v1) (2025). For 2 ≤ d ≤ n − 2 the paper defines m(n,d) as "the minimum number m such that every bridgeless graph of order n and size at least m has an orientation of diameter at most d" ([p. 2](https://arxiv.org/pdf/2508.17569v1#page=2)), and states:

- [**Conjecture 4**](https://arxiv.org/pdf/2508.17569v1#page=2) (p. 2): "For 2 ≤ d ≤ n − 2, we have m(n, d) = C(n−d, 2) + n + 2."
- [**Problem 7**](https://arxiv.org/pdf/2508.17569v1#page=10) (p. 10): "For n ≥ 5 and 3 ≤ d ≤ 4, construct a graph of order n and size C(n−d, 2) + n + 1 without an orientation of diameter at most d."
- [**Problem 8**](https://arxiv.org/pdf/2508.17569v1#page=10) (p. 10): "For 3 ≤ d ≤ n − 3, prove that every bridgeless graph of order n and size at least C(n−d, 2) + n + 2 has an orientation of diameter at most d."

(The paper writes C(a,2) as a binomial coefficient.) The paper proves Conjecture 4 for d = n − 2 and n ≥ 5, recalls it for d = 2 and n ≥ 5 from Cochran, Czabarka, Dankelmann and Székely, proves the lower bound for 5 ≤ d ≤ n − 2, and leaves 3 ≤ d ≤ n − 3 open.

**What this package proves about them, at d = 3.**

- **Conjecture 4 fails at d = 3 for every n ≥ 10000:** m(n,3) = C(n−3,2) + n + 1, one less than conjectured.
- **Problem 8 holds at d = 3 for every n ≥ 10000, with an edge to spare:** size C(n−3,2) + n + 1 already suffices.
- **Problem 7 at d = 3, for n ≥ 10000:** no *bridgeless* graph of order n and size C(n−3,2) + n + 1 lacks an orientation of diameter at most three, so the graph Problem 7 asks for does not exist if it must be bridgeless. The literal wording of Problem 7 omits "bridgeless"; read literally, a graph with a vertex of degree one has no orientation of finite diameter, and such graphs of these sizes exist for every n ≥ 5, so the literal problem is easy and is not what is claimed here.
- For 5 ≤ n < 10000 only the lower bound is proved. Nothing is proved for d = 4.

**Earlier work.** Conjecture 4 was already refuted, at n = 7, by [derekblair/math-proofs](https://github.com/derekblair/math-proofs/blob/3e404e229a3ffe04057f84d7379e3bb9d34b19f8/research/graph-conjecture-results-2026-11-25/boriboon-kittipassorn-conj4/BK73Answer.lean) ([PR #58](https://github.com/derekblair/math-proofs/pull/58), merged 26 November 2026, repository license Apache-2.0 added 29 November 2026): a computer-assisted Lean proof of m(7,3) = 14 and m(7,4) = 11 (predicted 15 and 12), whose README also draws the Problem 7 conclusion for n = 7 and d ∈ {3, 4} on the bridgeless reading. Note 14 = C(5,2) + 4, the formula above at n = 7, outside its proved range; this package extends the numerical lower bound to every n ≥ 5, using a different witness at n = 7. Later reports, dated 29 November 2026, also gave [a Lean proof of m(7,3) ≤ 14](https://github.com/lefttosolve2/open-math-agents/blob/ce09212fcd3b44a9b5aa7f9f4818e2edc7f05034/proofs/arxiv-2508.17569.lean#L449-L481), stated m(7,3) = 14 and reported exhaustive-search values m(7,4) = 11, m(8,3) = 19 and m(8,4) = 15 (the order-eight values are computational reports not checked here; m(8,3) = 19 = C(6,2) + 4 matches the formula above); a review dated 1 December 2026 independently confirmed m(7,3) = 14 by computer. None of these gives a general family or a result for large n. Lean statements of the negated conjecture and both seven-vertex equalities were proposed to google-deepmind/formal-conjectures ([PR #8302](https://github.com/google-deepmind/formal-conjectures/pull/8302), placeholder proofs linking to PR #58, closed unmerged). The general question is from Cochran, Czabarka, Dankelmann and Székely ([Graphs Combin. 37 (2021) 527–544](https://doi.org/10.1007/s00373-020-02261-x)), who proved for n ≥ 5 that m(n,2) = C(n,2) − n + 5, conjectured by Koh and Tay ([Graphs Combin. 18 (2002) 745–756](https://doi.org/10.1007/s003730200060)); for n ≥ 5 that result already gives the weaker bound m(n,3) ≤ C(n,2) − n + 5. Robbins ([Amer. Math. Monthly 46 (1939) 281–283](https://doi.org/10.2307/2303897)) showed that a connected graph has a strongly connected orientation exactly when it is bridgeless. An AI literature and prior-work search (arXiv, Crossref, OpenAlex, OpenCitations, Semantic Scholar where reachable, DataCite, zbMATH, MathOverflow, GitHub, formal-conjectures, openai/math and the Palomar registry, December 2026; GitHub search was rate-limited partway, so it was not exhaustive) found no earlier proof of the formula for all large n or of the general lower-bound family. This is not a claim of priority.

**Proof idea.** See [the informal proof](informal-proof.md).

1. *Budget.* Size at least C(n−2,2) + 4 means at most 2n − 7 missing edges. Bridgeless gives minimum degree at least two.
2. *Lower bound.* Take a clique on n − 2 vertices and a path a − x − y − b through the two other vertices, with distinct ends a, b in the clique. In a putative orientation of diameter at most three, reverse all arcs if necessary so that x → y. Then the forced directions leave a with the single exit x, so a cannot reach a third clique vertex in three steps.
3. *Free edges by counting.* Prescribe directions on selected edges and orient the rest by coins. For each ordered pair still requiring a route in the counting argument, greedily choose t = ⌈n/64⌉ disjoint "trials" (paths of length at most three, each fixing at most three coins); all t fail on at most a (7/8)^t share of the coin assignments. A union bound over n² pairs, n²·7^t < 8^t, leaves an assignment where every demand is met. No probability theory is used: everything is a count of Boolean assignments.
4. *Cases.* If every degree is at least n/16, every pair of distinct vertices has t internally disjoint three-step routes. Otherwise delete a vertex x of degree below n/16. If every other degree is at least n/5, at most one pair of the rest has fewer than n/16 common neighbours; a cyclic triangle or four-cycle (degree two at x) or one prescribed exit from each end of that pair (degree three or more) handles it. If a second vertex y has degree below n/5, delete it too and use two links between their remaining neighbourhoods if xy is absent. If xy is present and both vertices have at least two remaining neighbours, use it for one direction and a link for the other. If either vertex has just one remaining neighbour, name that vertex y and split the remaining neighbours of x into two dominating classes, using a helper adjacent to every other vertex of the remaining graph.
5. *Cutoff.* The graph estimates need n ≥ 5000; n²·7^t < 8^t with t = ⌈n/64⌉ holds whenever t ≥ 157, which is every n ≥ 9985; the theorem uses n ≥ 10000.

**Files.**
- `Challenge.lean`: the definitions the statements need (graphs on `Fin n`, size, `Sturdy`, `Orients`, `Three`, `Wins`, `SizeForces`) and the two statements, with deliberate proof placeholders. Its header comment reads Problem 7 as about bridgeless graphs, as above.
- `Solution.lean`: publicly imports both proved declarations from the library.
- `BK.lean` and `BK/`: the proof library (`BK` is the authors' initials). `Base` holds the definitions and the edge budget; `Lower` the lower bound; `Counting` and `Paths` the coin counting and union bound; `Cutoff` the numerical estimate; `Density` the dense case and common neighbours; `One` the single low-degree vertex; `Pair`, `Split` and `Singleton` the two low-degree vertices; `Upper` the case split; `BK.lean` assembles the threshold.

The two Comparator targets, in the namespace `BK`:

| Target | Statement |
|---|---|
| `diameter_three` | for n ≥ 10000: `IsLeast {m : ℕ \| SizeForces n m} ((n-2).choose 2 + 4)` |
| `sharpness` | for n ≥ 5: some `G : Graph n` is `Sturdy`, has `size G = (n-2).choose 2 + 3`, and has no orientation of diameter at most three (`¬ Wins G`) |

**Definitions against the paper.** Vertices are labelled `Fin n`; a graph is a symmetric loopless relation, so it is a simple graph of order n, and every notion used is invariant under relabelling. `size` is half the degree sum, the number of edges. `Sturdy G` says that every nontrivial cut has a crossing edge other than any one prescribed edge, that is, at least two crossing edges; for n ≥ 2 this is "connected and no bridge", the paper's bridgeless. `Orients G D` puts exactly one direction on each edge and no other arcs. `Three D a b` is a walk of at most three arcs (length zero when a = b), so `Wins G` is an orientation of diameter at most three. `SizeForces n m` quantifies over every size at least m, as the definition of m(n,d) does; it is monotone in m, so its least natural number is m(n,3).

## Verify

From this folder, using the pinned toolchain (`leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`, commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`, pinned in `lake-manifest.json`):

```sh
lake exe cache get
lake build
```

The two Solution theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The deliberate `sorry`s are confined to `Challenge.lean`. [Comparator](https://github.com/leanprover/comparator), run with `comparator.json`, checks that `Solution.lean` proves exactly the two Challenge statements with these axioms and replays the proofs with the Lean kernel, NanoDa and con-ron.

**AI disclosure.** Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification. Claude Opus 5.5 double-checked the Lean formalisation against the mathematical statements and documentation.

**Review.** AI reviews covered the Lean statements, proofs and documents, including two independent literature and attribution checks. A further review checked the revisions and publication wording. There was no human mathematical review. See `formalization.yaml`.

[Repository root](../)
