# Locating-dominating sets in twin-free digraphs: the two-thirds bound, corrected by sources

**Theorem.** Let G be a finite loopless digraph on n vertices in which no two distinct vertices have the same open in-neighbourhood or the same closed in-neighbourhood (G is twin-free), and let σ be the number of sources of G (vertices with no in-neighbour; σ ≤ 1). Then G has a locating-dominating set T with 3|T| ≤ 2n + σ: every vertex outside T has an in-neighbour in T, and distinct vertices outside T have distinct sets of in-neighbours in T. Opposite arcs are allowed, and G need not be connected.

In particular:

- **Without a source**, |T| ≤ 2n/3.
- **With a source**, |T| ≤ ⌊(2n+1)/3⌋ ≤ ⌈2n/3⌉, and the unrounded bound 2n/3 can fail. The directed triangle plus one isolated vertex is twin-free, and every dominating set of it has at least 3 vertices, more than 2n/3 = 8/3. The exact bound also fails trivially for the one-vertex digraph.

**Source.** This answers, in the form above, the question in Section 8 (Conclusion) of F. Foucaud, S. Heydarshahi and A. Parreau, [*Domination and location in twin-free digraphs*](https://doi.org/10.1016/j.dam.2020.03.025), Discrete Appl. Math. 284 (2020), 42–52 (arXiv:1910.05311): does every twin-free digraph of order n admit a locating-dominating set of size 2n/3? Read with a ceiling, ⌈2n/3⌉, the answer is yes for all twin-free digraphs. As an upper bound without rounding up, 2n/3 holds for source-free twin-free digraphs and fails in general. Foucaud, Heydarshahi and Parreau proved the bounds 4n/5 for source-free twin-free digraphs and 4n/5 + 1 for twin-free digraphs of order at least 3 (Corollaries 10 and 11 of arXiv:1910.05311v2). T. Bellitto, C. Brosse, B. Lévêque and A. Parreau, [*Locating-dominating sets in local tournaments*](https://doi.org/10.1016/j.dam.2023.04.010), Discrete Appl. Math. 337 (2023), 14–24, record the question as open and give the 2n/3 bound for quasi-twin-free digraphs of order at least 2 with a supervising vertex (arXiv:2109.03102v1, Theorem 18). Our literature search found no earlier answer; this is not a claim of priority. See section 9 of [the informal proof](informal-proof.md).

**Proof idea.** The proof uses the partition of the outside vertices by their in-neighbours in a set D, from the method of Theorem 8 of Foucaud, Heydarshahi and Parreau (arXiv:1910.05311v2).

1. Among the sets D containing every source, choose one that maximizes the number k of nonempty trace classes, then the number j of those classes with at least two vertices, then minimizes the number of non-sources in D.
2. A coordinate-selection argument shows that D has at most k non-sources.
3. Let X be the outside vertices alone in their nonempty class (|X| = k − j) and R the other outside vertices. Adding one outside vertex to D and comparing the classes marks at most one vertex of R per vertex of X. Every unmarked vertex of R has a nonempty repeated trace, and two unmarked vertices with the same trace have the same in-neighbours among all other vertices.
4. By twin-freeness, at most two unmarked vertices share a trace, so |R| ≤ |X| + 2j. Hence n ≤ (k + σ) + |X| + (|X| + 2j) = 3k + σ.
5. Leaving one outside vertex of each nonempty class out of T gives a locating-dominating set of size n − k, and 3(n − k) ≤ 2n + σ.

See [the informal proof](informal-proof.md).

**Files.**
- `Challenge.lean`: the four statements, written with a predecessor map `L : V → Set V` (`u ∈ L v` means an arc from u to v) and Mathlib's finite sets only, with deliberate proof placeholders.
- `Solution.lean`: the same statements, proved from the library.
- `DirectedLD.lean` and `DirectedLD/`: the proof library. `Basic` defines traces, the pattern families and the singleton vertices; `Optimal` makes the optimal choice of D; `Projection` bounds the non-sources of D; `Exchange` compares the classes after adding one vertex; `Markers` marks the exceptional vertices; `Twins` bounds the unmarked vertices per class; `Main` proves the bound; `Examples` checks the four-vertex example.

The four Comparator targets, all in the namespace `DirectedLD`:

| Target | Statement |
|---|---|
| `two_thirds` | every loopless twin-free digraph with σ sources has a locating-dominating set T with 3\|T\| ≤ 2n + σ |
| `two_thirds_source_free` | the same with every vertex having an in-neighbour, and 3\|T\| ≤ 2n |
| `isolated_hyp` | the directed triangle plus an isolated vertex is loopless and twin-free, and the isolated vertex is a source |
| `source_obstruction` | in that example every dominating set T has 3\|T\| > 2n |

The Lean statements place no condition on the digraph beyond looplessness and the two twin exclusions: no connectivity, no positive order, no exclusion of quasi-twins and no decidability assumptions. Domination and location are required only outside T, as in the paper. The library also proves sharpness for the source-free directed triangle (`triangle_hyp`, `triangle_lower` in `DirectedLD/Examples.lean`), which is not a Comparator target. The infinite sharpness families are informal.

## Code provenance

The [FoucaudHenning library](https://github.com/wispiANt/lean-proofs/tree/3c9c45236276d1ed277e35fb9083cb11ceba0690/locating-total-domination/FoucaudHenning) in `locating-total-domination` is licensed under Apache-2.0. In `DirectedLD/Basic.lean` we adapt its `restrict_tr` and `shrink` to predecessor traces and reuse `growth`. In `DirectedLD/Projection.lean` we reuse its `project_family` from `Projection.lean`. This package does not import that library.

## Verify

From this folder, using the pinned toolchain (`leanprover/lean4:v4.35.0-rc2`, Mathlib tag `v4.35.0-rc2`, commit `065356127b1d`, pinned in `lake-manifest.json`):

```sh
lake exe cache get
lake build
```

`two_thirds`, `two_thirds_source_free` and `source_obstruction` depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`; `isolated_hyp` uses only `propext` and `Quot.sound`. The finite example is checked by kernel `decide`. The deliberate `sorry`s are confined to `Challenge.lean`. [Comparator](https://github.com/leanprover/comparator), run with `comparator.json`, checks that `Solution.lean` proves exactly the four Challenge statements with these axioms and replays the proofs with the Lean kernel, NanoDa and con-ron.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

AI review covered the Lean statements and proofs.

No human mathematical review is claimed.

See [formalization.yaml](formalization.yaml).

[Repository root](../)
