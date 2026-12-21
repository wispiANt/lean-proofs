# Locating-total domination in twin-free graphs: the two-thirds bound

**Theorem.** Let G be a finite simple graph on n vertices with no isolated vertex, in which no two distinct vertices have the same open neighbourhood or the same closed neighbourhood (G is twin-free). Then G has a locating-total dominating set D with |D| ≤ 2n/3: every vertex of G, including each member of D, has a neighbour in D, and distinct vertices outside D have distinct neighbourhoods within D. The graph need not be connected.

**Source.** This proves Conjecture 1 of F. Foucaud and M. A. Henning, [*Locating-total dominating sets in twin-free graphs: a conjecture*](https://doi.org/10.37236/5147), Electron. J. Combin. 23(3) (2016), #P3.9 (arXiv:1503.02950), restated as Conjecture 1 by D. Chakraborty, F. Foucaud, A. Hakanen, M. A. Henning and A. K. Wagler, [*Progress towards the two-thirds conjecture on locating-total dominating sets*](https://doi.org/10.1016/j.disc.2024.114176), Discrete Math. 347 (2024), 114176 (arXiv:2211.14178). Foucaud and Henning proved the conjecture for graphs without 4-cycles and proved the general bound 3n/4; Chakraborty et al. proved it for cobipartite, split, block and subcubic graphs, and it was known for line graphs and connected twin-free claw-free cubic graphs. Our literature search found no earlier proof of the full conjecture; this is not a claim of priority. See section 8 of [the informal proof](informal-proof.md).

**Proof idea.** The proof compares two locating-total dominating sets, adapting Foucaud and Henning's proof of the 3n/4 bound (their Theorem 7, whose starting set has the marker property of their Theorem 5).

1. Take a minimum total dominating set S, breaking ties by maximizing the number of vertices in S with at least two neighbours in S. Let P be the vertices of S that are the only S-neighbour of some vertex outside S. Every other vertex a of S then has a *marker* in P whose only S-neighbour is a, so the trace on P identifies each vertex of S outside P.
2. Enlarge S to a maximal D whose number k of outside neighbourhood classes grows at least as fast as D. Then the vertices in singleton classes distinguish any two vertices of a repeated class. Leaving out one vertex per class gives the first set, of size n − k.
3. The second set keeps at most k(S) coordinates of S, chosen to preserve the outside classes of S, the rest of D, the singleton classes, and at most one reserved vertex of S per repeated class. It has size at most 2k.
4. If n − k > 2n/3, then 2k < 2n/3, so one of the two sets works.

See [the informal proof](informal-proof.md).

**Files.**
- `Challenge.lean`: the statement `FoucaudHenning.conjecture_1`, written with Mathlib's `SimpleGraph` and neighbourhood sets only, with a deliberate proof placeholder.
- `Solution.lean`: the same statement, proved by `FoucaudHenning.two_thirds`.
- `FoucaudHenning.lean` and `FoucaudHenning/`: the proof library. `Basic` defines traces, total domination and location; `Markers` builds the starting set and its markers; `Refine` refines the classes and builds the first set; `Projection` chooses the retained coordinates; `Reserve` makes the reservations; `Exchange` builds the second set.

The Lean statement places no condition on the graph beyond the three hypotheses of the conjecture: no isolated vertex, injective open neighbourhoods and injective closed neighbourhoods. It covers disconnected graphs and the empty graph. It does not formalize sharpness of the bound.

## Verify

From this folder, using the pinned toolchain (`leanprover/lean4:v4.35.0-rc2`, Mathlib tag `v4.35.0-rc2`, commit `065356127b1d`, pinned in `lake-manifest.json`):

```sh
lake exe cache get
lake build
```

The solution theorem `FoucaudHenning.conjecture_1` depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The deliberate `sorry` is confined to `Challenge.lean`. [Comparator](https://github.com/leanprover/comparator), run with `comparator.json`, checks that `Solution.lean` proves exactly the Challenge statement with these axioms and replays the proof with the Lean kernel, NanoDa and con-ron.

**AI disclosure.** Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

The research was coordinated by a GPT-6.3 Astra orchestrator directing GPT-6.3 Astra agents (the proof, the informal write-up and this formalization), and double-checked by Claude Opus 5.5, under the direction of wispiANt. Claude Opus 5.5 sessions also ported the proof to this template and edited the documents. All reviews were done by AI agents; there was no human mathematical review. See `formalization.yaml`.

[Repository root](../)
