# Bollobás–Scott mixed hypergraph bipartitions: a counterexample at rank six and a proof at rank four

**Theorem (rank six fails).** For every M there is a finite simple hypergraph with m ≥ M edges, all of size 3 or 6 and both sizes present, in which every bipartition (empty classes allowed) has a class meeting fewer than 7m₃/8 + 63m₆/64 − m/10000 edges, where m_j counts edges of size j.

**Theorem (rank four holds, simple hypergraphs).** For every ε > 0, every finite simple hypergraph with sufficiently many edges of sizes 1 to 4 has a bipartition in which each class contains at most m₁/2 + m₂/4 + m₃/8 + m₄/16 + εm edges. Equivalently, each class meets at least m₁/2 + 3m₂/4 + 7m₃/8 + 15m₄/16 + o(m) edges, with one signed o(m) error. No degree or codegree condition is assumed.

**What this says about the sources.**

- **Display (19).** B. Bollobás and A. D. Scott, [*Problems and results on judicious partitions*](https://doi.org/10.1002/rsa.10062), Random Structures Algorithms 21 (2002), 414–430, ask on p. 16 of the [author's version](https://people.maths.ox.ac.uk/scott/Papers/judprob.pdf) whether every hypergraph with m_j edges of size j ≤ r has a bipartition in which each class meets at least m₁/2 + 3m₂/4 + ⋯ + (1 − 2⁻ʳ)m_r + o(m) edges. S. Lin and Q. Zeng state this as Conjecture 1.4 of [*On several judicious partitioning problems of graphs and hypergraphs*](https://arxiv.org/abs/2610.19800v1), arXiv:2610.19800v1 (2026). Lean proves that it is false (it fails at r = 6) and that it holds at r = 4 for simple hypergraphs. It was known for r = 2 (Ma–Yen–Yu 2010; Hou–Zeng 2017) and r = 3 (Lin–Zeng 2026). Rank 5 is not settled here.
- **Display (14) for k = 2, r = 4.** Restricted to 4-uniform hypergraphs, the rank-four theorem is the conjecture of Bollobás and Scott, [*Judicious partitions of hypergraphs*](https://doi.org/10.1006/jcta.1996.2744), J. Combin. Theory Ser. A 78 (1997), 15–31, restated as display (14) on p. 11 of the 2002 paper (at most m/kʳ + o(m) edges per class), for two classes and simple hypergraphs. Hou, Wu, Zeng and Zhu claimed r = 4 in [SIAM J. Discrete Math. 32 (2018), 505–521](https://doi.org/10.1137/17M1128484); their [2020 erratum](https://doi.org/10.1137/20M1360505) withdraws it (the key lemma is false "even in the case k = 2"; the conjecture "remains open for r ≥ 4"), after Spink and Tiba ([Random Structures Algorithms 56 (2020)](https://doi.org/10.1002/rsa.20908)) found the gap. Lin and Zeng, [arXiv:2611.13660v1](https://arxiv.org/abs/2611.13660) (Nov. 2026), say the bipartition form "remains open in general". For simple 4-uniform hypergraphs with m ≥ 1 edges, Lin and Zeng (arXiv:2610.19800v1, Theorem 1.10) give four classes each meeting at least 37m/64 − O(m^(8/9)) edges; Corollary 1.11 gives 4m/7, the Bollobás–Thomason bound, for sufficiently large m. Display (14) at k = 2 instead bounds the edges inside each of two classes. Three or more classes at r = 4, and r ≥ 5, are not settled here.
- **More colours and restricted classes.** For k ≥ 2 colours, the k-class form for simple hypergraphs (each class within ∑ₑ k^(−|e|) + o(m) internal edges) fails whenever the allowed sizes include s′ = max(s,3) and 2s′ (`negative`). It holds through rank three (`positive`, a weaker consequence of Lin–Zeng's Theorem 1.5). Three sharp thresholds hold under a pair-codegree, short-extension or vertex-density hypothesis.
- **Prior work.** Write β₂ = ∑ⱼ mⱼ/2ʲ and let Δ be the maximum degree. [Hu and Xu](https://doi.org/10.1016/j.disc.2026.115349) give a bisection with internal bounds β₂ and β₂ + Δ/2 (Theorem 1.4). This implies (19) when Δ = o(m), but the loss can be linear at a heavy vertex. [Tang, Xu and Wang](https://doi.org/10.1007/s10114-016-4736-8) give β₂ + εm on both sides for large n under layerwise density conditions or a degree bound with no isolated vertices (Theorem 1.2). [Wu and Hou](https://doi.org/10.1007/s10878-017-0153-x) prove the uniform bound for fixed r ≥ 3, k ≥ 2 and m = Ω(n^(r−3+ε)) for fixed ε > 0 (Theorem 1.3). These results overlap restricted cases of the rank-four theorem. We make no novelty claim for `positive`, `dense_threshold`, `positive_four` or `published_four`. For the rank-six disproof, an AI literature and prior-work search found no earlier counterexample, disproof or formalization; this is not a claim of priority. See section 10 of [the informal proof](informal-proof.md).

**Proof idea.**

1. *Rank six.* Take a hub and B blocks of L vertices (L = 10⁶h, B = L⁴/5000). The edges are all triples through the hub and all 6-sets inside a block. A class meets every edge not inside the other class, so it suffices that one class contains more than m₃/8 + m₆/64 + m/10000 edges. A binomial Jensen bound gives this. If the hub's class holds at least 46.02% of the ordinary vertices, its triples and 6-sets suffice; otherwise the other class holds more than 53.98% and its 6-sets suffice. An o(m) error is eventually at least −m/10000.
2. *All colours.* For each fixed k ≥ 2, b ≥ 2 and r ≥ 2(b + 1), suitable block counts and sizes give arbitrarily large examples with edge sizes b + 1 and r that defeat every k-colouring by a linear amount. The second-order margins in this argument are positive when r − 1 > 2b.
3. *Positive thresholds.* Colour the few high-degree vertices one at a time by comparing positive roots of a polynomial (adapting Lin–Zeng, §4). Discard the few edges the hypothesis controls, and colour the rest at random with a second-moment bound.
4. *Rank four.* Delete the edges inside the bounded set of high-degree vertices (simplicity makes them few). This reduces to a finite problem: colour the hubs deterministically and the other vertices by independent blocks of at most two, with both expected internal counts at most the benchmark. If that fails, every state of hub signs has a red/blue crossing in a shift parameter. A self-consistent stationary law on the hub signs (a fixed point, by the cubical Sperner lemma) prices every edge type, and the priced total contradicts the failure. The scalar inequalities are exact integer polynomial certificates checked by the Lean kernel.

**Theorems for finite simple hypergraphs** (namespace `BollobasScott`, checked by Comparator against `Challenge.lean`):

| Target | Statement |
|---|---|
| `not_bollobas_scott` | `¬ Conjecture`: display (19) fails (at r = 6) |
| `arbitrarily_large_counterexamples` | the rank-six theorem above |
| `negative` | k ≥ 2, 1 ≤ s ≤ r, r ≥ 2 max(s,3): `¬ Good k s r` |
| `positive` | k ≥ 2, 1 ≤ s ≤ r ≤ 3: `Good k s r` |
| `Companion.sharp_threshold` | k ≥ 2, 3 ≤ s ≤ r, pair codegrees at most δm: good iff r < 2s |
| `core_threshold` | k ≥ 2, h ≥ 2, 1 ≤ s ≤ h+1, s ≤ r, at most δm edges extend any nonempty T by fewer than h vertices: good iff r < 2(h+1) |
| `dense_threshold` | k ≥ 2, a ≥ 1, 1 ≤ s ≤ a+2, s ≤ r, (n+1)^a ≤ δm for n vertices: good iff r < 2(a+2) |
| `Hub.one_heavy_four` | two colours, sizes 1 to 4, every degree except at one vertex at most D, D, E ≥ 0 and 16m(D+1) ≤ E²: each class within ∑ₑ 2^(−\|e\|) + E + 1 |
| `positive_four` | `Good 2 1 4`: the rank-four theorem, internal form |
| `published_four` | `AsymptoticBound 4`: display (19) at r = 4, meeting form |

`Good k s r`: for every ε > 0 there is M such that every finite simple hypergraph with at least M edges, all of size in [s, r], has a colouring `V → Fin k` with every class containing at most ∑ₑ k^(−|e|) + εm edges. The restricted predicates (`Companion.Good`, `CoreGood`, `DenseGood`) choose δ > 0 after ε. All positive results are for **simple hypergraphs** (`Hypergraph V = Finset (Finset V)`); the disproof's simple examples also refute a version with repeated edges. Section 9 of [the informal proof](informal-proof.md) says how each definition reads the sources.

**Files.**
- `Challenge.lean`: the definitions and the ten statements, with deliberate proof placeholders. It imports only Mathlib.
- `Solution.lean`: the same statements, proved from the library.
- `BollobasScott.lean` and `BollobasScott/`: the proof library. `Basic` (definitions), `Counting` (the two-colour formulations, binomial Jensen bounds), `Counterexample` (the obstruction for all k, the rank-six family), `Thresholds` (root rounding, the positive directions), `RankFour` (one exceptional vertex) and `RankFourFull/` (the rank-four theorem: `Transfer` reduces it to the finite problem; `Construction` and `Crossing` turn a failure into a crossing; `Chain`, `ChainFamily` and `BoxMap` build the self-consistent law; `Partition`, `Assembly` and the payment modules price the edges; `RealWitness` checks the scalar certificates; `Complete` exports the theorems).
- `Supplement/Prices.lean`: the independent-block rounding used by the rank-four reduction (`simultaneous_blocks`, `energy_bound`), and reductions that are not Comparator targets (`Hub.four_iff_several`, `Reserve.fractional_iff_prices`, `Reserve.assign_two_iff`).
- `BollobasScott/RankFourFull/Box/`: the cubical Sperner lemma and the fixed-point theorem for the unit cube, from [harfe/fixed-point-theorems-lean4 at 93a3eed](https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c/FixedPointTheorems), under the MIT license; [its license and copyright notice](BollobasScott/RankFourFull/Box/LICENSE) are kept. Only the imports changed in `cubical_sperner_prep.lean`, `cubical_sperner.lean` (`strong_cubical_sperner`) and `apply_cubical_sperner.lean` (`fixed_point_unit_cube`).

## Verify

From this folder, using the pinned toolchain (`leanprover/lean4:v4.35.0-rc2`, Mathlib tag `v4.35.0-rc2`, commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`, pinned in `lake-manifest.json`):

```sh
lake exe cache get
lake build
```

The default targets are `BollobasScott`, `Challenge` and `Solution`; `Supplement.Prices` is built as a dependency. All ten Solution theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The deliberate `sorry`s are confined to `Challenge.lean`. [Comparator](https://github.com/leanprover/comparator), run with `comparator.json` (the ten targets above), checks that `Solution.lean` proves exactly the Challenge statements with these axioms and replays the proofs with the Lean kernel, NanoDa and con-ron.

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification. Claude Opus 5.5 double-checked the Lean formalisation against the mathematical statements and documentation. Reviews: a Claude Opus 5.5 whole-package Lean read (all ten statements and the full Lean proof, including rank four); a GPT-6.3 Astra read of the statements and the informal proof against the Lean; and GPT-6.3 Astra literature reads and re-reads of the claims. The package was revised following these reviews. There has been no human mathematical review. See `formalization.yaml`.

Licensed under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), except `BollobasScott/RankFourFull/Box/`, which is under the MIT license.

[Repository root](../)
