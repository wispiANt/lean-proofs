# The switch graph has the largest diameter in the perfect matching association scheme

**Theorem.** For n ≥ 2, let μ be a partition of n other than [1ⁿ], and let X_μ be the graph on the perfect matchings of K₂ₙ in which two matchings are adjacent when their union is a set of disjoint cycles of lengths 2μ₁, …, 2μ_k (a common edge counting as a part 1). Write D_μ for its diameter, r = n − (number of parts of μ) and q = Σ⌊μᵢ/2⌋. Then:

- **Conjecture 30.** X_μ is connected and D_μ ≤ D_[2,1ⁿ⁻²] = n − 1: the switch graph has the largest diameter.
- **Uniform bounds.** ⌈(n − 1)/r⌉ ≤ D_μ ≤ min(n − 1, 4⌈⌊n/2⌋/q⌉); as q ≤ r ≤ 2q, D_μ = Θ(n/r) uniformly.
- **Strict bound.** For n ≥ 5, every μ other than the switch [2,1ⁿ⁻²] has D_μ ≤ n − 2.
- **Maximizers.** D_μ = n − 1 exactly for the switch, for [3] at n = 3 and for [2,2] at n = 4.

**Source.** Conjecture 30 of H. Gupta, A. Herman, A. Lacaze-Masmonteil, R. Maleki and K. Meagher, [*On the second largest eigenvalue of certain graphs in the perfect matching association scheme*](https://doi.org/10.37236/15092), Electron. J. Combin. 33(3) (2026), #P3.39 (Conjecture 6.2 of arXiv:2510.17135): "The diameter of X_[2,1ⁿ⁻²] is the largest diameter of all the graphs in the perfect matching association scheme." The paper confirms it by computer for n ≤ 10. The value D_[2,1ⁿ⁻²] = n − 1, and the switch distance n − c for c alternating cycles, are due to R. H. Jennings (Sém. Lothar. Combin. 74 (2017), Art. B74e, 10 pp.; arXiv:1306.3611); the package proves them again. Connectivity for all n ≥ 2 already follows from Higman's criterion, as recalled by Sheikh, since Sheikh treats the action of S₂ₙ on perfect matchings as primitive (for n ≥ 3; at n = 2 the only graph is a triangle). For n ≥ 5 it also follows from the proofs of the paper's Conjecture 29, which give a spectral gap of at least 2n − 1. Sheikh (J. Algebraic Combin. 45 (2017)) computed the largest diameter over all relations, n − 1, for 3 ≤ n ≤ 9, and a public repository reports a computer check of the conjecture for n ≤ 17, without a general proof. Our literature search found no earlier proof, disproof or formalization of the conjecture, the strict bound, the maximizers or the uniform bounds; this is not a claim of priority. See section 12 of [the informal proof](informal-proof.md).

**Proof idea.**

1. Any two matchings A, B can be charted: the 2n points become L₁…Lₙ, R₁…Rₙ with A = {LᵢRᵢ} and B = {LᵢR_s(i)}; the pair is μ-related exactly when s has cycle type μ. Distances then depend only on cycle types of permutations, and composing permutations composes paths.
2. *Lower bound.* Along a walk, the transposition length of the product of the endpoint partner maps grows by at most 2r per step; for a pair charted by an n-cycle that product has transposition length 2(n − 1), so D_μ ≥ ⌈(n − 1)/r⌉. For the switch (r = 1) a shortest transposition word realizes this, giving Jennings' distance n − c and diameter n − 1.
3. *Batch lemma.* Any k ≤ q disjoint switches can be done in two μ-steps, through an explicit common μ-neighbour. Writing every permutation as a product of two involutions and splitting each into batches gives connectivity and D_μ ≤ 4⌈⌊n/2⌋/q⌉.
4. *Comparison.* Every relation other than the switch has r ≥ 2. Apart from the all-twos relation, every 3-cycle and every product of two transpositions costs at most two μ-steps, so a permutation of transposition length d costs at most 2⌈d/2⌉. Cutting a full cycle into blocks of the lengths of μ factors it into one μ-step and a cycle on n − r points of transposition length n − 1 − r; since r ≥ 2 this gives D_μ ≤ n − 1. For all twos the batch bound gives D_μ ≤ 4, enough for n ≥ 6; an explicit path handles n = 4, and n = 2 is the switch.
5. *Strictness.* For n ≥ 5 and all twos, D_μ ≤ 4 ≤ n − 2. Otherwise the only hard cases are a full cycle and, for odd n, transposition length n − 2. For r ≥ 3 the block construction saves a step. For r = 2, first reduce a full cycle to its residual cycle. If pairing still falls short, the remaining target p has transposition length d ≥ 3 and moves at most d + 2 < 2d points. A move b of type μ supported on those points agrees with p on two of them, so b⁻¹p moves at most d points. Its transposition length is at most d − 1 and has the same parity as d, hence is at most d − 2. Explicit matchings settle n = 4, where [2,2] reaches diameter 3.

See [the informal proof](informal-proof.md).

**Files.**
- `Challenge.lean`: the definitions the statements need (perfect matchings as fixed-point-free involutions, charts, the relation, the graph `X μ`, the switch partition, rank, capacity and ceiling) and the four statements, with deliberate proof placeholders.
- `Solution.lean`: the same statements, proved from the library.
- `MatchingDiameter.lean` and `MatchingDiameter/`: the proof library. `Basic`, `Charts`, `Type` and `Fidelity` set up matchings and charts and check the relation and the matchings against the paper's definitions and Mathlib's perfect matchings; `Slots`, `Template` and `Batch` prove the batch lemma; `Layers` and `Uniform` prove connectivity and the upper bound; `Length` and `Metric` prove the lower bound and the switch distance; `Pairs`, `Blocks`, `Four` and `Sharp` prove the comparison; `Peel` and `Strict` the strict bound; `Small` the small orders and the maximizers.

The four Comparator targets, all in the namespace `MatchingDiameter`:

| Target | Statement |
|---|---|
| `conjecture30` | for n ≥ 2 and μ ≠ [1ⁿ]: `X μ` is connected, its diameter is at most that of `X (switch hn)`, and the latter is n − 1 |
| `diameter_bounds` | ⌈(n − 1)/r⌉ ≤ diam `X μ` ≤ min(n − 1, 4⌈⌊n/2⌋/q⌉) |
| `diameter_strict` | for n ≥ 5 and μ ≠ [1ⁿ], [2,1ⁿ⁻²]: diam `X μ` ≤ n − 2 |
| `diameter_maximizers` | diam `X μ` = n − 1 iff μ is the switch, or n = 3 and μ = [3], or n = 4 and μ = [2,2] |

The points are the perfect matchings of the complete graph on `Fin n ⊕ Fin n` (2n labels; the two summands carry no structure), each given by its partner map; `perfectEquiv` in `MatchingDiameter/Fidelity.lean` is a bijection with Mathlib's perfect matchings of the complete graph, and `related_iff` shows that the relation is the paper's: the cycle partition of the product of the two partner maps contains two copies of every part of μ, including ones. Mathlib's `SimpleGraph.diam` is 0 for a disconnected graph, so connectivity is part of `conjecture30`. The library also proves `diameter_scale` (n ≤ 2·D_μ·r and D_μ ≤ 4⌈n/r⌉), which is not a Comparator target.

## Verify

From this folder, using the pinned toolchain (`leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, pinned in `lake-manifest.json`):

```sh
lake exe cache get
lake build
```

The four Solution theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The deliberate `sorry`s are confined to `Challenge.lean`. [Comparator](https://github.com/leanprover/comparator), run with `comparator.json`, checks that `Solution.lean` proves exactly the four Challenge statements with these axioms and replays the proofs with the Lean kernel, NanoDa and con-ron.

**AI disclosure.** Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

The paper proof and the Lean formalization were done by a GPT-6.3 Astra orchestrator directing GPT-6.3 Astra agents, under the direction of wispiANt. Claude Opus 5.5 sessions ported the package to this template, double-checked it (the Lean definitions against the paper, the build, axioms and Comparator, and the Lean proof against the informal proof) and edited the documents. All reviews were done by AI agents: a Claude Opus 5.5 read of the Lean package found it ready, and two GPT-6.3 Astra literature reads checked the sources and attribution. There was no human mathematical review. See `formalization.yaml`.

[Repository root](../)
