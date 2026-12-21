# Rainbow connection number at most 2 above half the order plus a constant

**Theorem.** Let G be a finite simple graph on n vertices.

- **Ore-type bound.** If d(x) + d(y) ≥ n + 1024 for every pair of distinct nonadjacent vertices x, y, then the edges of G have a red/blue colouring in which every pair of distinct nonadjacent vertices is joined by a path of two edges of different colours. For nonempty G, this is exactly rc(G) ≤ 2 by Remark 1.2 of the source paper.
- **Minimum-degree bound.** If δ(G) ≥ n/2 + 512, the same holds.
- **Conjecture 6.1.** Consequently Conjecture 6.1 of Barát, Boyadzhiyska and Freschi holds with C = 512.

**Source.** Conjecture 6.1 of J. Barát, S. Boyadzhiyska and A. Freschi, [*Rainbow connecting 2-colorings of super-Dirac graphs*](https://arxiv.org/abs/2609.11437), arXiv:2609.11437v1 (10 Sep 2026), p. 11: "There exists a universal constant C > 0 such that, if G is a graph with δ(G) ≥ v(G)/2 + C, then rc(G) ≤ 2." The paper notes (p. 3) that it is not known whether any constant works. The same question was asked earlier. Caro, Lev, Roditty, Tuza and Yuster ([Electron. J. Combin. 15 (2008), #R57](https://doi.org/10.37236/781)) proved that δ(G) ≥ n/2 + log n suffices (Theorem 1.5) and asked for the minimum-degree threshold (Problem 4.3). Gimbel ([ITI Series 2024-687](https://iti.mff.cuni.cz/series/2024/687.pdf)) proved n/2 + log₂ n − 1 (the bound as recorded in Hahn's problem) and conjectured that a constant suffices. Gimbel (PDF p. 2) credits Xueliang Li with the constant-surplus question in a private communication and cites Chartrand. We interpret the question with two colors, as in Gimbel’s examples and theorem. Hahn (Problem 4.1 of [arXiv:2411.10046](https://arxiv.org/abs/2411.10046)) asks whether some constant c works, and in particular whether c = 0 does. The theorem answers the first question of Hahn's problem and Gimbel's conjecture affirmatively, with c = 512. It does not settle:

- the case δ(G) ≥ n/2 (Question 1.1 of the source paper, and the second question of Hahn's problem);
- Question 6.3 of the source paper (degree sum at least n on nonadjacent pairs, with no surplus);
- the best constant, or the exact threshold asked for by Caro et al.

The constant 512 is chosen for convenience. The source paper (after Remark 1.2) gives 2k-regular graphs on 4k + 1 vertices with rc ≥ 3, so n/2 cannot be replaced by (n − 1)/2. Our literature search found no earlier proof of Conjecture 6.1 or of any constant surplus; this is not a claim of priority. See section 9 of [the informal proof](informal-proof.md).

**Proof idea.**

1. *Signed rows.* Represent each vertex x by its neighbourhood vector and by its complement, with Hamming distance d. The degree-sum condition gives every nonadjacent pair at least 1024 common neighbours, and puts the row of x within 2k of the complement row of y when x, y are nonadjacent with k common neighbours.
2. *Scales.* Use scales K = 2¹⁰, 2²⁰, 2⁴⁰, … (each the square of the last). At scale K, a nonadjacent pair with at most K² common neighbours is *near*.
3. *Protected cut.* Start from a random coordinate as a cut of the vertices. Going down the scales, recentre labels near a sparse set of centres, using a random radius with harmonic law between K³ and K⁵. This bounds the total weight of cuts separating two rows by a constant times their distance, and makes it constant around each centre. Then at every scale at most K⁹ near pairs fall on one side, and none of them touches a vertex of high near-degree or an exceptional vertex.
4. *Colouring.* Colour each edge by whether it crosses the cut, so crossing nonedges start with rainbow paths and same-side nonedges do not. For each same-side nonedge, mark one edge of each common-neighbour path, choosing the edge that lies on few other short-codegree paths (a larger scale, K⁸, controls this). Flip marked edges independently with a rate depending on the scale.
5. *Union bound.* Same-side nonedges are repaired with probability close to 1. Crossing nonedges keep at least 512 paths whose flip rates are small. The expected number of failing pairs is below 1, so a good colouring exists. Every probability in the proof is a finite rational weight.

See [the informal proof](informal-proof.md).

**Files.**
- `Challenge.lean`: the definition `TwoRainbow` and the three statements, with deliberate proof placeholders.
- `Solution.lean`: the same statements, proved from the library.
- `Rainbow.lean` and `Rainbow/`: the proof library. `Coins`, `Graph` and `Scale` give the product formula for independent edge flips, the union bound and the scale arithmetic; `Repair` and `Marks` repair the colouring from a protected cut; `Safety` chooses the marked edges; `Packing`, `Metric`, `Mixed` and `Centres` build the signed rows, the exceptional sets and the centres; `Radius`, `Move`, `Law` and `Cut` construct the protected cut.

The three Comparator targets, all in the namespace `Rainbow`:

| Target | Statement |
|---|---|
| `ore_surplus_1024` | if `card V + 1024 ≤ degree x + degree y` for all distinct nonadjacent `x`, `y`, then `TwoRainbow G` |
| `minimum_degree_surplus_512` | if `(card V : ℚ)/2 + 512 ≤ minDegree G`, then `TwoRainbow G` |
| `conjecture_6_1` | `∃ C : ℕ`, for every finite type `W` and graph `H` on it with `2 ≤ card W` and `(card W : ℚ)/2 + C ≤ minDegree H`, `TwoRainbow H` |

`TwoRainbow G` says that some colouring `c : Sym2 V → Bool` gives every pair of distinct nonadjacent vertices `x`, `y` a common neighbour `w` with `c s(x,w) ≠ c s(y,w)`. Only the values on edges matter, so this is a 2-edge-colouring of G, and for nonempty G it is the paper's Remark 1.2 form of rc(G) ≤ 2; the package does not define rc itself. The Lean statement of Conjecture 6.1 differs from the paper's only in ways that do not weaken it: the constant is a natural number chosen before the graph (any real C can be rounded up; the proof uses 512), graphs with fewer than two vertices are excluded (TwoRainbow holds vacuously there and the degree hypothesis fails for positive C), and the degree condition is compared in ℚ, so n/2 is exact for odd n.

## Verify

From this folder, using the pinned toolchain (`leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`, commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`, pinned in `lake-manifest.json`):

```sh
lake exe cache get
lake build
```

The three Solution theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The deliberate `sorry`s are confined to `Challenge.lean`. [Comparator](https://github.com/leanprover/comparator), run with `comparator.json`, checks that `Solution.lean` proves exactly the three Challenge statements with these axioms and replays the proofs with the Lean kernel, NanoDa and con-ron.

**AI disclosure.** Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification. Claude Opus 5.5 double-checked the Lean formalisation against the mathematical statements and documentation. Reviews: a Claude Opus 5.5 whole-package Lean read (the Lean proof, the statements and the documents; ready), two GPT-6.3 Astra literature reads and a GPT-6.3 Astra re-read; their corrections are applied here. No human review. See `formalization.yaml`.

[Repository root](../)
