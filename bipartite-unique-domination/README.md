# The maximum size of bipartite graphs with a unique minimum dominating set (Koch–Narayan Conjecture 1)

**Theorem.** Let G be a finite bipartite graph on n vertices without isolated vertices, whose domination number γ ≥ 2 is attained by a unique dominating set. Then n ≥ 3γ. Write t = n − 3γ, B = (n − γ) + 2(γ − 1)(t + 1), x₊ = max(x, 0), and let all divisions be floor divisions. Then:

- **Exact maximum.** G has at most M(n, γ) = B + (2γ − 4 − t)₊²/8 + (t − 2γ + 3)₊²/4 edges, and for every γ ≥ 2 and n ≥ 3γ a connected such graph has exactly M(n, γ) edges.
- **Perfect domination.** If moreover G is perfectly dominated (the dominating set is independent and every other vertex has exactly one neighbour in it), G has at most B + (γ − 2 − t)₊²/2 + (t − 2γ + 3)₊²/4 edges, again attained by a connected graph. Some perfectly dominated graph attains M(n, γ) exactly when t = 0 or t ≥ 2γ − 6. At n = 4γ − 2 the two maxima differ by (γ − 2)²/8; at γ = 4, n = 13 they are 22 and 21.
- **Extremal graphs for n > 3γ.** An explicit list of all graphs attaining M(n, γ) when n > 3γ: for γ ≥ 3 one marked construction with optimal parameters, and for γ = 2 also the mapped and double-star two-centre patterns (constant maps are already covered by the marked construction). The case n = 3γ is not classified.
- **Prescribed degrees.** Sharp bounds for perfectly dominated graphs with prescribed pool sizes and with a prescribed split of the centres and outside vertices between the two sides.

**Source.** G. Koch and D. Narayan, [*Maximal bipartite graphs with a unique minimum dominating set*](https://arxiv.org/abs/2511.01719v1), arXiv:2511.01719v1 (2025), [Conjecture 1, p. 2](https://arxiv.org/pdf/2511.01719v1#page=2): "Let G be a bipartite graph without isolated vertices with order n and dominating number γ. Let G have a unique minimum dominating set. If γ ≥ 2 and n ≥ 3γ, then the size of G, s(G), is bounded above by m(n, γ) = 2γ + 2⌈γ/2⌉⌊γ/2⌋ + min{n − 3γ, 2⌈γ/2⌉ − ⌊γ/2⌋ + 1}(2⌈γ/2⌉ + 1) + Σ_{i=1}^{Φ} ((2⌈γ/2⌉ + 1) + ⌈i/2⌉) where Φ(n, γ) = max(0, n − 3γ − 2⌈γ/2⌉ − ⌊γ/2⌋ + 1)." The paper proves the bound for γ = 2 (Theorem 11) and n = 3γ (Theorem 12), and constructs in Theorem 4 a graph attaining m(n, γ) with a corrected Φ. The printed Φ differs from the construction. Theorem 4's construction uses Φ = max(0, n − 3γ − 2⌈γ/2⌉ + ⌊γ/2⌋ − 1); the two agree for γ = 2, 3. The formal-papers-2025 folder of Google DeepMind already documents this discrepancy. We use “corrected” for the construction reading, without assuming an author correction. On [p. 8](https://arxiv.org/pdf/2511.01719v1#page=8) the authors add: "We have began to categorize which extremal UMD set graphs have only one construction - a perfectly dominated one - but this topic is beyond the scope of this project."

**What this says about the paper.** Conjecture 1 is false, under either reading of Φ, and it was refuted before this package: see Prior work. Comparing M with m (section 9 of [the informal proof](informal-proof.md), a short argument on top of the Lean maximum): M(n, γ) = m(n, γ) for γ = 2, for γ = 3 and for n = 3γ, so Conjecture 1 holds there and is sharp; M(n, γ) > m(n, γ) for every γ ≥ 4 and n > 3γ. The `case3_*` targets prove in Lean, without the comparison argument, that for γ = 2a ≥ 4 and n = 7a + 1 + 2t, t ≥ 1, the Case 3 construction of Theorem 4 (with the intended m(n, γ) edges there) is beaten by (a − 1)t edges at the same part sizes and centre split. The comparison leaves Theorem 4's existence claim intact. For the p. 8 question (which parameters have only one extremal construction, a perfectly dominated one) the package gives, for n > 3γ, all extremal graphs and exactly when a perfectly dominated one is among them; this package does not classify n = 3γ. A Python check (`compare_m.py`) recomputes the comparison for γ ≤ 39, n − 3γ ≤ 300.

**Prior work.** Fraboni and Shank (Australas. J. Combin. 46 (2010) 91–99, p. 92) credit Gunther, Hartnell, Markus and Rall (1994) with the two-private-neighbour observation, which gives n ≥ 3γ without isolated vertices. According to Fraboni and Shank (pp. 91–92), Fischermann, Rautenbach and Volkmann (Discrete Math. 260 (2003) 197–203) conjectured the general-graph maximum and proved the n = 3γ case. Fraboni and Shank proved γ = 2. The 2 December 2026 FlareZ123/sniper README and [Ximing Wang's 3 December 2026 abstract](https://doi.org/10.5281/zenodo.24793808) report the general-graph formula C(n − γ, 2) − γ(γ − 2) for all γ ≥ 2 and n ≥ 3γ. Wang also reports a Lean formalization.

Conjecture 1 was refuted before this package: by the Demonstrandum artifacts repository (RESULTS.md section 11, June 2026; n = 13, γ = 4, 22 > 21 edges, with Python certificates for γ = 4, 5, 6 up to n = 20, both readings of Φ; Demonstrandum also reports 26 verified violations from an unbalanced-split family and a single-program exhaustive search finding the 13-vertex example smallest and unique up to isomorphism), and in Lean by the-omega-institute/trureturing (`KochNarayanRefutation`, October 2026; 14 vertices, 28 > 26 edges, refuting both readings), kyleglsn22-spec/open-problems-lab (`Lab/KochNarayan`, November 2026; the 13-vertex graph) and google-deepmind/formal-papers-2025 (`arxiv/2511.01719`, December 2026; the paper's proved results and a counterexample (16, 4), 37 > 31, to the printed statement). The Lean4Human publication L4H-20261210-041721-8226 registers the printed statement and on 10 December 2026 merged a Lean disproof invoking the trureturing result. SulkBash also gave a Lean disproof in November 2026, followed by AmitPinchasi’s shorter proof using the same 13-vertex graph. Both state the printed version. At (13, 4) both indices vanish, so 22 edges beat both bounds. Proving that 22 is optimal and that the perfect maximum is 21 requires more than this witness. Google DeepMind’s PaperLib formalizes the private-neighbour and order bounds. Its companion paper project proves the two boundary bounds and constructs perfect examples at the construction count. See `formalization.yaml` for declarations and revisions. These comparisons concern statements and source text. We did not rerun those projects.

On 2 December 2026, [FlareZ123/sniper](https://github.com/FlareZ123/sniper/blob/dd63cd9684b74a8d59e083f255b5afd09813edf4/problems/unique-min-domination-edge-extremum/README.md#L21-L44) reported a family beating both bounds for every γ ≥ 4 and n > 3γ, the exact γ = 3 maximum for all n ≥ 9, an equivalent formula for the unrestricted bipartite maximum for all parameters, and extremal classifications including n = 3γ. It also reported an isomorphism count conditional on the classification. Its README labels the general maximum and classification as provisional and says they still need review. We compared statements only. This package gives independent Lean proofs of the maximum and the classification for n > 3γ. Priority for the separate perfectly dominated maximum, attainment threshold and prescribed pool-size bound is unknown. See section 12 of [the informal proof](informal-proof.md).

**Proof idea.**

1. *Exchanges.* Uniqueness forbids every replacement of some centres (members of D) by as many outside vertices that still dominate. This gives each centre a pool of at least two private neighbours and a short list of forbidden patterns between the pools of two opposite centres and the shared outside vertices (those with two or more centre neighbours).
2. *Ledger.* Counting edges side by side, with a = |A|, b = |B| centres on the two sides and r, s the excess outside vertices of the two sides, gives e(G) ≤ (n − γ) + H(a, b, r, s) − L + (charges of shared vertices), where H = 2ab + 2br + 2as + rs and L counts the missing edges between pools beyond the forced ones.
3. *Charging.* Two-centre witnesses bound the shared-vertex terms. When both sides contain centres, reversing the sides or shifting parameters can absorb the remaining error. With centres on only one side, a separate count gives a strict bound.
4. *Optimization.* The upper bound is n − γ plus the maximum of F = H + (a − 1)(r − s) − s over a, b ≥ 1 and r, s ≥ 0 with a + b = γ and r + s = t. An optimum has s = 0 or a = 1. The marked construction realizes n − γ + F for every feasible choice in a connected graph.
5. *Equality.* Tracing equality through the ledger and the charging gives the extremal graphs for n > 3γ; the perfect bound is the same ledger with no shared vertices.

See [the informal proof](informal-proof.md).

**Files.**
- `Challenge.lean`: the definitions the statements need and the sixteen statements, with deliberate proof placeholders.
- `Solution.lean`: the same statements, proved from the library.
- `Perfect.lean`: perfectly dominated graphs encoded by centres and an owner map; the prescribed-degree and prescribed-split bounds and constructions, and the Case 3 comparison.
- `KochNarayan.lean` and `KochNarayan/`: the general problem. `Exchange` (the graph model and the exchange lemmas), `Count` (edge ledger), `Charges`, `Columns`, `Deficit` and `Upper` (the upper bound), `Opt` (the integer optimization), `Construction` and `Maximum` (constructions, the maximum and the perfect maximum), `Rigidity` and `Classification` (extremal graphs), `Two` (an independent check of the two-centre patterns).
- `compare_m.py`: the numerical comparison of M with m(n, γ) (Python 3, no dependencies; a few seconds).

The sixteen Comparator targets:

| Target | Statement |
|---|---|
| `KN.sharp_maximum` | for γ ≥ 2, n ≥ 3γ: every graph has at most `allFormula n γ` = M(n, γ) edges, and a connected graph attains it |
| `KN.perfect_sharp_maximum` | the same for perfectly dominated graphs with `perfectFormula n γ`, attained by a connected perfectly dominated graph |
| `KN.perfect_attains_iff` | some perfectly dominated graph attains M(n, γ) iff n = 3γ or n − 3γ ≥ 2γ − 6 |
| `KN.Net.extremal_classification` | for n > 3γ: a graph attains M(n, γ) iff, for one orientation of the sides, its parameters are optimal and it is the marked construction (`standard`) or one of the two-centre patterns (`exceptional`) |
| `KN.sharing_gain_at` | M(4γ − 2, γ) − (perfect maximum) = ⌊(γ − 2)²/8⌋ |
| `KN.thirteen_four` | at γ = 4, n = 13 the two maxima are 22 and 21 |
| `Perfect.Stars.encoding` | every bipartite graph with an independent indexed set of centres, each other vertex adjacent to exactly one centre, has the centre/owner-map form |
| `Perfect.Stars.edge_list` | the edge list of that form lists each edge once |
| `Perfect.Stars.prescribed_upper` | with pool sizes pᵢ, q_j: at most P + Q + PQ − Σᵢⱼ min(pᵢ, q_j) edges |
| `Perfect.Stars.prescribed_attain` | attained for all pool sizes ≥ 2, connected when both sides have centres |
| `Perfect.Stars.split_upper` | with a, b centres and pool totals P, Q, no isolated vertices: at most P + Q + PQ − 2ab − min(P − 2a, Q − 2b) edges |
| `Perfect.Stars.split_attain` | attained by a connected graph for a, b ≥ 1, P ≥ 2a, Q ≥ 2b |
| `Perfect.Stars.case3_exceeded` | γ = 2a ≥ 4, n = 7a + 1 + 2t, t ≥ 1: a connected graph with the Case 3 split has (a − 1)t edges more than the Case 3 count `kochNarayan a t` |
| `Perfect.Stars.case3_family` | the same graph with its order, colouring, part sizes, unique minimum dominating set of size 2a and perfect domination spelled out |
| `Perfect.Stars.case3_quadratic` | along t = a the excess is at least n²/200 |
| `Perfect.Stars.case3_seventeen` | at γ = 4, n = 17: 44 edges against the Case 3 count 43 at this split. Both global maxima are 49 |

**How the Lean statements relate to the paper.** A graph is `KN.Net V`: a finite vertex type, a symmetric relation `G`, a chosen proper 2-colouring `col` (so `G` is bipartite and loopless; the statements hold for every choice of bipartition), no isolated vertex, and a set `D` that dominates with closed neighbourhoods (every vertex is in `D` or adjacent to a member) and equals every dominating set of at most `|D|` vertices. So `D` is the unique minimum dominating set and γ = |D|, as in Conjecture 1. `Net.edges` counts each edge once, as a pair from colour `false` to colour `true`. `isPerfect` is the equivalent form of the paper's Definition 6 (D independent, every other vertex adjacent to exactly one member). Connectivity is required only of the witnesses (`KN.Realized`). The formula m(n, γ) is not defined in Lean; `Perfect.Stars.kochNarayan a t` is the Case 3 count of Theorem 4, which equals m(7a + 1 + 2t, 2a) with the Φ of the construction (section 9 of the informal proof). n = 3γ is outside `extremal_classification`.

## Verify

From this folder, using the pinned toolchain (`leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`, commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`, pinned in `lake-manifest.json`):

```sh
lake exe cache get
lake build
python3 compare_m.py
```

The sixteen Solution theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound` (`KN.thirteen_four` only on `propext`). The deliberate `sorry`s are confined to `Challenge.lean`. [Comparator](https://github.com/leanprover/comparator), run with `comparator.json`, checks that `Solution.lean` proves exactly the sixteen Challenge statements with these axioms and replays the proofs with the Lean kernel, NanoDa and con-ron.

From the [repository root](https://github.com/wispiANt/lean-proofs), with the pinned Lean toolchain and its Mathlib cache available, run

```sh
python3 -I scripts/check-lean-sources.py
scripts/check-challenge.sh bipartite-unique-domination
python3 -I scripts/axiom-probe.py bipartite-unique-domination
scripts/verify-comparator.sh bipartite-unique-domination
```

## Provenance

| Files | Origin and changes | Licence |
|---|---|---|
| `*.lean`, `KochNarayan/*.lean`, `compare_m.py`, documentation and package configuration | Written for this project. The comparison script checks examples independently of Lean. No third-party proof code was copied. | Apache-2.0 |
| `lake-manifest.json` | Lake dependency lock for `lakefile.toml` and the toolchain above. [Mathlib](https://github.com/leanprover-community/mathlib4/tree/065356127b1dc0016f66b7283ce0ce2c4055aa55) is an unmodified dependency. | Mathlib is Apache-2.0 |

**AI disclosure.** Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

**Review.** The Lean formalization was independently reviewed by Claude Opus and GPT-6.3 Astra. The Opus reviewer used Claude Opus 5.6.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. The version supplied to Opus had the same Lean files and build inputs as this release. The version supplied to Astra had the same Lean files and build inputs as this release.

Earlier development checks included a Lean review by Claude Opus 5.5 and two literature reviews by GPT-6.3 Astra. The independent reviews examined the statements, proofs, documentation and verification records. We corrected the exposition and expanded prior-work credit afterward. There has been no human review.
