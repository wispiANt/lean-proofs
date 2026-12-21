# Brualdi's interchange diameter conjecture holds asymptotically with a sharp agreement correction

Let A and B be r × c binary matrices (r, c ≥ 1) with equal corresponding row sums and equal corresponding column sums. An interchange replaces a 2 × 2 submatrix [[1,0],[0,1]] by [[0,1],[1,0]] or back. Let i(A,B) be the least number of interchanges taking A to B. Write h_x for the number of rows in which A and B agree in column x, g_i for the number of columns in which they agree in row i, and h = Σ_x h_x.

**Theorem (uniform bound, `uniform_interchange`).** A shortest interchange path from A to B exists, and

  i(A,B) ≤ rc/4 − max( Σ_x h_x²/(4r), Σ_i g_i²/(4c) ) + rc / max(r,c)^{1/4}.

**Theorem (asymptotic form, `asymptotic_interchange`).** For every ε > 0 there is N such that for all r, c ≥ 1 with max(r,c) ≥ N and all such A, B,

  i(A,B) ≤ rc/4 − max( Σ_x h_x²/(4r), Σ_i g_i²/(4c) ) + εrc  and  i(A,B) ≤ rc/4 − h²/(4rc) + εrc.

One threshold N serves every pair of margins and every aspect ratio; only the larger dimension has to grow, and the smaller one may stay bounded.

**The correction is sharp (`circulant_lower_bound`).** For n ≥ 1 and 2d ≤ n there are n × n matrices with equal margins and exactly n − 2d agreements in every row and every column, joined by an interchange path, such that every path has length at least d(n − d). For them the upper bound's main term is n²/4 − (n − 2d)²/4 = d(n − d). So the agreement correction is exact to leading order at every rational agreement density p/q: take n = 2kq, d = k(q − p) and let k grow.

**Every size (`interchange_bound`).** i(A,B) ≤ (2 − π²/6)rc and 10000·i(A,B) < 3551·rc for all r, c ≥ 1. This improves Goya's bound 115rc/288 ≈ 0.3993rc, the strongest published bound for all sizes that we found.

**Brualdi's conjecture remains open.** Brualdi (1980) conjectured i(A,B) ≤ rc/4 for all such A, B. This package does not prove it. It proves the conjecture up to an error o(rc) that is uniform in the margins and the aspect ratio, with the sharp agreement correction above; the bound i(A,B) ≤ (2 − π²/6)rc < 0.3551rc for every size; and, for complementary matrices (A and B differ in every cell), the exact bound rc/4 under each condition listed under *Exact quarter-area results* below. For complementary matrices the conjecture is equivalent to the Brualdi–Shen conjecture that every Eulerian orientation of K_{r,c} decomposes into directed 4-cycles, which also remains open.

## The other results

*Fractional feedback and directed girth.* In a bipartite digraph with parts of sizes r and c (P x and N x the in- and out-neighbours of column x), nonnegative arc lengths costing at least one on every directed cycle, digons included, have total L with Σ_x (|P x|² + |N x|²) ≤ 2r(L + D), where D is the degree imbalance (`fractional_feedback_bound`). Consequences: g·e ≤ 4rc for a balanced bipartite digraph with e arcs and directed girth at least g (`directed_girth_bound`), attained at every even girth by uniform blow-ups of directed cycles (`girth_sharp`), with all equality cases classified (`girth_equality_iff`); a balanced orientation of density above 1/2 has a directed 4- or 6-cycle (`four_or_six_cycle`); and Σ_v d_v(d_v + 1) ≤ 2nL in every loopless Eulerian digraph on n vertices (`eulerian_fractional_feedback_bound`).

*Cycle packing.* Every bipartite digraph has a fractional packing of directed cycles, with unit arc capacities, of total weight max(0, Σ_x (|P x|² + |N x|²)/(2r) − D) (`fractional_cycle_packing`). Any such packing of a bipartite orientation with e arcs meeting b rows rounds to arc-disjoint directed cycles, losing at most √(b(b − 1)e)/2 (`round_cycle_packing`). Toggling these cycles drives the uniform bound.

*Rectangle covers in the complete case.* Let S be a ±1 matrix with zero row and column sums. Then S is a sum of its alternating rectangles in which negative coefficients occur only on rectangles through any one prescribed row (`signed_decomposition`). With 2m rows, S has nonnegative integral rectangle covers of multiplicities m − 1 and m (`consecutive_covers`) and of every multiplicity t ≥ (m − 1)(m − 2) (`eventual_covers`). Multiplicity one is the Brualdi–Shen conjecture; these results give it for two and four rows.

*Exact quarter-area results.* For complementary matrices, a path of length at most rc/4 exists exactly when the ±1 sign matrix of A is a sum of its alternating rectangles (`antipodal_iff`, no margin hypothesis). Replacing every cell by a b × d block turns a cover of multiplicity bd into a partition and back (`product_cover_iff`). Hence for complementary matrices with equal margins and a base dimension 2m, the repeated matrices are at distance exactly (rb)(cd)/4 whenever bd is a nonnegative integer combination of m − 1 and m, in particular whenever bd ≥ (m − 1)(m − 2) (`repeated_antipodal`). Without repetition, the partition exists whenever, for some reference column, the graph joining two columns whose normalized entries show all four sign pairs is a forest (`forest_decomposition`).

## Prior work and overlap

Our literature search (December 2026; Google Scholar was not reachable) found no earlier statement of the uniform asymptotic theorem or its agreement correction, nor of targets 1, 3, 5, 9, 10, 11, 12, 17 and 19 below. This is not a claim of priority. Already known:

- **Girth six.** Shen and Yuster (2002, Theorem 1.1) proved that density above 2/3 in an Eulerian bipartite digraph forces a directed cycle of length at most four (a digon or a directed 4-cycle). At density exactly 2/3 with no such cycle they proved biregularity and divisibility of both part sizes by three, and gave the sharp construction from Brualdi and Shen (2002). This is target 2 at g = 6 and target 4 at k = 3. Target 6 further shows that every equality case at g = 2k ≥ 6 is a uniform blow-up of a directed 2k-cycle. Girth 4 is immediate. Target 3 improves Goya's (2016) sufficient density 9/16 to 1/2.
- **Eulerian feedback.** Huang, Ma, Shapira, Sudakov and Yuster (2013, Theorem 1.1) bound the minimum size of a feedback arc set of an Eulerian digraph with n vertices and m arcs below by m²/(2n²) + m/(2n). Target 8 with Cauchy–Schwarz gives the same bound for fractional feedback, a strengthening. The fractional dicycle-cover formulation goes back to Borobia, Nutov and Penn (1996).
- **Antipodal equivalence.** Target 16 is known in essence: Walkup (1965) relates minimal interchanges to disjoint cycles, and Brualdi–Shen (2002) and Yuster (2005) use this to reduce the complementary case to 4-cycle decomposition. The Lean form is part of this package.
- **Integral packing.** Nutov and Yuster (2007) showed that integral and fractional directed cycle packing numbers differ by o(n²). Target 9 is an explicit finite rounding in the bipartite setting.
- **Earlier diameter bounds.** Qian (1999, 2002) improved the trivial bound rc/2 by lower-order terms (2002: rc/2 − t(t − 1)(4t + 1)/6 with t = √(rc/(r + c))). Brualdi and Shen (2002), Shen and Yuster (2002) and Goya (2016) gave (3 + √17)rc/16, 5rc/12 and 115rc/288, respectively. Seymour and Spirkl (2020) study short directed cycles in bipartite digraphs under minimum outdegree conditions, a different hypothesis from targets 2–4.

**Signed decomposition.** Subtracting the two consecutive covers of target 14 expresses the sign matrix as an integer combination of rectangles alternating in that matrix. Target 13 also confines all negative terms to rectangles through a prescribed row.

**The square case.** Del Valle Vega (2015) claims the Brualdi–Shen conjecture for Eulerian orientations of K_{2n,2n}, and Bagga and Beineke (2025, Theorem 20) state it as established on that basis. The informal proof of [Palomar entry 000043](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-09-000043) (Section 5) gives an explicit example on which the triangle-decomposition step of that proof fails. This is a gap in the proof, not a counterexample to the statement. We therefore do not rely on the square claim, and no result here depends on it. If it holds, it gives multiplicity one for square complete sign matrices (targets 14, 15) and for square bases in target 18.

**Overlap with Palomar entry 000043.** That entry proves that every Eulerian orientation of K_{r,c} has a fractional directed 4-cycle packing of weight rc/4 (`fractional_c4_eulerian`, with the matching upper bound `fractional_c4_eulerian_le`) and, for r ≤ c, at least (rc/4)(1 − √(2r/c)) arc-disjoint directed 4-cycles (`c4_packing_eulerian`).
- Target 7 (`fractional_cycle_packing`) in the complete balanced case gives weight rc/4. Every cycle there has at least four arcs and the total capacity is rc, so all weight lies on 4-cycles. This is the existence conclusion of `fractional_c4_eulerian` and is prior work; target 7 itself allows missing arcs and imbalance.
- In the complete balanced case with 0 < r ≤ c, target 9 (`round_cycle_packing`) applied to target 7 guarantees at least (rc/4)(1 − 2√((r − 1)/c)) arc-disjoint directed cycles; its statement does not specify their lengths. `c4_packing_eulerian` guarantees at least (rc/4)(1 − √(2r/c)) arc-disjoint directed 4-cycles: the same count at r = 2 and a larger one for r > 2.
- For complementary matrices with equal margins, target 11 (`asymptotic_interchange`) gives i ≤ rc/4 + o(rc) as max(r,c) grows; the reverse bound i ≥ rc/4 follows by counting changed cells. Entry 000043 states asymptotic 4-cycle packing and the corresponding distance corollary informally, for growing min(r,c). It uses the Nutov–Yuster transfer for bounded aspect ratios and its own finite 4-cycle bound for diverging ratios. That finite bound also handles a bounded smaller side, so together its arguments already give this complementary case for growing max(r,c).
- For 2m rows, the construction in entry 000043's proof of Theorem 1(a) already gives the multiplicity-m half of target 14 (`consecutive_covers`): before weighting, each arc lies in exactly m of its 4-cycles (alternating rectangles). Section 11 of this package's informal proof also constructs a cover of multiplicity m − 1.

This package does not import that Lean library.

## The nineteen Comparator targets

All in the namespace `BipartiteFeedback`; statements in [Challenge.lean](Challenge.lean).

| # | Target | Statement |
|---|---|---|
| 1 | `fractional_feedback_bound` | Σ_x (\|P x\|² + \|N x\|²) ≤ 2r(L + D) for cycle-covering arc lengths of total L, imbalance D |
| 2 | `directed_girth_bound` | balanced, directed girth ≥ g: g·e ≤ 4rc |
| 3 | `four_or_six_cycle` | a balanced orientation with rc < 2e has a directed 4- or 6-cycle |
| 4 | `girth_sharp` | for k, a, b ≥ 1, a balanced digraph on parts of sizes ka, kb with directed girth ≥ 2k and 2k·e = 4(ka)(kb) |
| 5 | `interchange_bound` | a shortest path exists, 10000·i < 3551·rc and i ≤ (2 − π²/6)rc |
| 6 | `girth_equality_iff` | g·e = 4rc iff g = 2 and all arcs both ways, or g = 4 and a complete orientation, or g = 2k ≥ 6 and a uniform blow-up of a directed 2k-cycle |
| 7 | `fractional_cycle_packing` | a unit-capacity fractional cycle packing of weight max(0, Σ_x (\|P x\|² + \|N x\|²)/(2r) − D) |
| 8 | `eulerian_fractional_feedback_bound` | loopless Eulerian digraph on n vertices: Σ_v d_v(d_v + 1) ≤ 2nL |
| 9 | `round_cycle_packing` | a unit-capacity fractional packing rounds to arc-disjoint cycles with loss ≤ √(b(b − 1)e)/2 |
| 10 | `uniform_interchange` | i ≤ rc/4 − max(Σ_x h_x²/(4r), Σ_i g_i²/(4c)) + rc/max(r,c)^{1/4} |
| 11 | `asymptotic_interchange` | for ε > 0, one N for all margins and shapes: the same with error εrc, and with correction h²/(4rc) |
| 12 | `circulant_lower_bound` | n × n matrices with n − 2d agreements per line, a path between them, every path of length ≥ d(n − d) |
| 13 | `signed_decomposition` | sign matrix = sum of alternating rectangles, negative terms only through a chosen row |
| 14 | `consecutive_covers` | 2(k + 1) rows: nonnegative covers of multiplicities k and k + 1 |
| 15 | `eventual_covers` | 2(k + 1) rows: nonnegative covers of every multiplicity t ≥ k(k − 1) |
| 16 | `antipodal_iff` | complementary matrices: a path of length ≤ rc/4 iff the sign matrix is a sum of its alternating rectangles |
| 17 | `product_cover_iff` | the b × d repetition of a sign matrix has a partition iff the matrix has a cover of multiplicity bd |
| 18 | `repeated_antipodal` | complementary, equal margins, a base dimension 2(k + 1), bd ≥ k(k − 1) or bd ∈ ℕk + ℕ(k + 1): a shortest path of length exactly (rb)(cd)/4 |
| 19 | `forest_decomposition` | crossing graph at a reference column a forest: every normalized row profile is balanced and the sign matrix is a sum of its alternating rectangles |

In targets 14, 15 and 18 the Lean parameter k is m − 1, where 2m is the number of rows (or, in 18, of rows or columns).

## Files

- `Challenge.lean`: the definitions the statements use and the nineteen statements, with deliberate proof placeholders.
- `Solution.lean`: imports the proofs from the library.
- `Brualdi.lean` and `Brualdi/`: the proof library. `Completion` and `Feedback` prove target 1; `Girth`, `Sharp`, `Consequences` and `Equality` targets 2–4 and 6; `Extract`, `Switch`, `Potential` and `Diameter` target 5; `Packing` target 7; `Eulerian` target 8; `Transfer/` targets 9–12; `Rectangles` targets 13–15; `Antipodal`, `EdgeColour`, `ColumnLift`, `Blowup` and `Repeated` targets 16–18; `Forest` target 19.
- `informal-proof.md`: the mathematical argument; the table above maps each target to its declaration and the list above to its proof modules.

## Verify

From this folder, using the pinned toolchain (`leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, pinned in `lake-manifest.json`):

```sh
lake exe cache get
lake build
```

The nineteen Solution theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound` (`#print axioms` after `import Solution`). The deliberate `sorry`s are confined to `Challenge.lean`. [Comparator](https://github.com/leanprover/comparator), run with `comparator.json`, checks that `Solution.lean` proves exactly the nineteen Challenge statements with these axioms and replays the proofs with the Lean kernel and NanoDa.

**AI disclosure.** Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

A GPT-6.3 Astra orchestrator directing GPT-6.3 Astra agents did the research and the Lean, under the direction of wispiANt. Claude Opus 5.5 ported the package to this template, double-checked it (build, axioms and Comparator) and edited the documents. All reviews were done by AI agents: an earlier Claude Opus 5.5 read covered 15 of the 19 targets, and a later Claude Opus 5.5 whole-package read covered all 19. Two GPT-6.3 Astra literature reads checked the attributions and the comparison with earlier work. There was no human mathematical review. See `formalization.yaml`.

[Repository root](../)
