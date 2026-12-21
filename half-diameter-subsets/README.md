# Half-diameter subsets of planar point sets: Conjecture 21 of Dumitrescu and Lángi is false

**Theorem.** In the Euclidean plane (the complex numbers), let `best X` be the largest size of a subset of a finite set X avoiding every distance in (1/2, 1], and let g(n) be the least value of `best X` over n-point sets X of diameter 1. Then:

- **Construction.** For every k ≥ 1 there is a set of 7k − 1 points in which every subset of diameter at most half the diameter of the set has at most k points.
- **All sizes.** For every n there is an n-point set with the same property for k = ⌈(n + 1)/7⌉.
- **Upper bound.** For n ≥ 2, g(n) ≤ ⌈(n + 1)/7⌉ = ⌊n/7⌋ + 1.
- **Disproof.** There is no real C with g(n) ≥ n/6 − C for all sufficiently large n. So Conjecture 21, g(n) = n/6 − O(1), is false.

**Source.** Conjecture 21 of A. Dumitrescu and Z. Lángi, [*Avoiding Distances*](https://arxiv.org/abs/2610.24803v2), arXiv:2610.24803v2 (Conjecture 22 in v1): "g(n, (1/2, 1]) = n/6 − O(1)." Their Theorem 16 proves g(n) ≥ n/7 (by the covering of a set of unit diameter by 7 sets of diameter 1/2, which their proof attributes to Lenz [31, 32]) and gives an example with g(n) ≤ ⌈n/6⌉. A disc of radius 1/4 has diameter 1/2, so Theorem 3 of A. Bezdek and O. Henderschedt, [*Shrinking the Jung radius*](https://arxiv.org/abs/2407.03553v2) (arXiv:2407.03553v2), also gives g(n) ≥ ⌈n/7⌉. P. Bateman and P. Erdős ([Amer. Math. Monthly 58 (1951), 306–314](https://doi.org/10.1080/00029890.1951.11999682)) proved that no 7 points have all their distances in (1/2, 1], so g(7) = 2.

With these lower bounds (not formalized here), the upper bound pins down the answer: g(n) = ⌈n/7⌉ when 7 does not divide n, g(7) = 2, and g(7k) is k or k + 1. For k ≥ 2 these bounds leave g(7k) ∈ {k, k + 1}. Y. Shmalo's Theorem A ([*Exact values in a fractional Jung problem*](https://doi.org/10.5281/zenodo.24614847), Zenodo, 2026) settles the related disc problem, N_{7k}(1/4) = k for k ≥ 2; an upper bound for points in a disc does not by itself bound the size of every half-diameter subset.

The result is an elementary variant of known examples. For n = 6 it is the paper's pentagon with a centre point, which is also the n = 6 example of Bezdek and Henderschedt. At n = 7k − 1 with k ≥ 2, Bezdek and Henderschedt's Example 2 (v2, Section 3, Case 3) already has the same regular odd rim (6k − 1 points evenly spaced on a circle of radius 1/2) and the same number k of central points (on a small circle). Its rim diameter is strictly smaller than twice its radius, so taking the central cluster sufficiently small separates every central point from every rim point by more than half the configuration diameter. We show that every subset of diameter at most half the configuration diameter has at most k points, then thin the configuration to arbitrary n. This is not a claim of priority.

**Proof idea.**

1. Put m = 6k − 1 vertices on the unit circle. At cyclic separation d the distance is 2 sin(πd/m). The largest, at d = 3k − 1, is the diameter D, and D < 2 because m is odd. For d ≥ k the distance exceeds 1 because k/m > 1/6; in particular D > 1.
2. Add k distinct points jε/k (0 ≤ j < k) on the real axis, with ε = min((1 − D/2)/2, D − 1). Every centre-to-vertex distance lies in (D/2, D], and the cluster has diameter below D, so the diameter stays D.
3. A subset of diameter at most D/2 lies in one part. Its vertices are pairwise at cyclic separation below k, so after lifting the indices past the wrap-around they lie in k consecutive integers. Either way it has at most k points.
4. For any n, take k = ⌈(n + 1)/7⌉ and any n of the 7k − 1 points. Thinning can only lower the diameter, and for n ≥ 2 rescaling to diameter 1 keeps the bound, so g(n) ≤ k.
5. At n = 7k − 1 a bound g(n) ≥ n/6 − C would give k ≤ 6C + 1 for arbitrarily large k.

See [the informal proof](informal-proof.md).

**Files.**
- `Challenge.lean`: the definitions `best`, `g` and `Cap` and the four statements, with deliberate proof placeholders.
- `Solution.lean`: the same statements, proved from the library.
- `DL21.lean` and `DL21/`: the proof library. `Defs` holds the definitions; `Polygon` the vertices and chord lengths; `Outer` the polygon's diameter and its half-diameter subsets; `Cluster` adds the centre cluster and assembles the configuration; `DL21.lean` proves thinning, rescaling and the rounding ⌈(n + 1)/7⌉ = ⌊(n + 7)/7⌋.

The four Comparator targets, all in the namespace `DL21`:

| Target | Statement |
|---|---|
| `construction` | for k ≥ 1, some 7k − 1 points satisfy `Cap X k`: every subset of diameter at most diam X / 2 has at most k points |
| `all_sizes` | for every n, some n points satisfy `Cap X ⌈(n + 1)/7⌉` |
| `upper_bound` | for n ≥ 2, g n ≤ ⌈(n + 1)/7⌉ |
| `disproof` | no real C and natural N have n/6 − C ≤ g n for every n ≥ N |

`g n` is the infimum over n-point sets of diameter 1; for n ≥ 2 the construction makes it a minimum. In a set of diameter 1, avoiding (1/2, 1] means having diameter at most 1/2. The disproof negates the eventual lower bound n/6 − C, which every reading of n/6 − O(1) implies.

## Verify

From this folder, using the pinned toolchain (`leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`, commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`, pinned in `lake-manifest.json`):

```sh
lake exe cache get
lake build
```

The four Solution theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The deliberate `sorry`s are confined to `Challenge.lean`. [Comparator](https://github.com/leanprover/comparator), run with `comparator.json`, checks that `Solution.lean` proves exactly the four Challenge statements with these axioms and replays the proofs with the Lean kernel, NanoDa and con-ron.

**AI disclosure.** Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

A GPT-6.3 Astra orchestrator directed GPT-6.3 Astra agents, and a Claude Opus 5.5 orchestrator directed Claude Opus 5.5 agents; Claude Opus 5.5 also ported and double-checked the package. A GPT-6.3 Astra scouting agent found the conjecture and proposed the route, and GPT-6.3 Astra agents supplied the construction, proved the thinning bound and wrote the Lean formalization. A Claude Opus 5.5 agent checked the Lean statement against the paper, rebuilt the proof, recomputed the configuration for small cases and checked the literature; Claude Opus 5.5 agents wrote the informal proof and the documents, and Claude Opus 5.5 ported the package to this template and double-checked it (build, axioms, Comparator, literature). Reviews: a Claude Opus 5.5 read of the whole Lean proof against the paper and the informal proof (faithful; cross-model, as the Lean is by GPT-6.3 Astra agents) and two GPT-6.3 Astra literature reads, whose corrections are applied here. There was no human review. See `formalization.yaml`.

[Repository root](../)
