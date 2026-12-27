# A counterexample to Shan’s linear intersecting transversal inequality

In the first sentence of [Problem 8.3, p. 32](https://arxiv.org/pdf/2612.20621v1#page=32), Erfang Shan asks whether every linear intersecting $r$-uniform hypergraph with $r\ge6$ satisfies $(r+1)\tau\le n+m$.

Here $n$ counts all vertices, including isolates, $m$ counts edges, and $\tau$ is the minimum size of a set meeting every edge. The minimum exists because the whole vertex set meets every edge of positive size.

[`ShanLinear.counterexample`](Solution.lean) answers **no**. There is a simple hypergraph with 29,028,692 vertices and 94,249 edges of size 5,544. Every pair of distinct edges meets in exactly one vertex. Every transversal has at least 5,273 vertices, whereas the proposed bound allows at most 5,252.

The [proof](informal-proof.md) counts placements of small designs on affine lines. It proves existence without printing a placement. The exact transversal number and the exact extremal coefficient remain undetermined here. Priority is unknown.

## Related results

[Shan](https://arxiv.org/pdf/2612.20621v1#page=24) proves the inequality for $m\le r+1$ (Corollary 6.5) and for ranks six and seven (Theorem 6.10). Theorem 6.6 gives an asymptotic limit compatible with failure at a particular rank. Shan also discusses earlier work on the coefficient by Vázquez-Ávila and by Vázquez-Ávila and Becerra Solis (§2.3).

| Rank | Bound | Paper and Lean statement |
|---|---|---|
| 8 | $9\tau\le n+m$ | [Matthew Fong, theorem on p. 1](https://github.com/matthewfongappdev-lgtm/shan-transversal-r8/blob/aaeaa4ef855158b8aad5b063af0a5d1ed14788fa/paper/Fong-Shan-8.3-r8.pdf) · [`P034.main_theorem`](https://github.com/matthewfongappdev-lgtm/shan-transversal-r8/blob/aaeaa4ef855158b8aad5b063af0a5d1ed14788fa/Problems/P034.lean) |
| 9 | $10\tau\le n+m$ | [Open Math Lab, Theorem 1](https://github.com/ZenzerJs/shan-transversal-r9/blob/9161c3dc622752c6e7c77e8121e587ff148d7f6a/preprints/The-symmetric-transversal-coefficient-at-uniformity-nine-December-22-2026/paper.pdf) · [`ShanRankNineArithmetic.AcceptanceAudit.rank_nine_coefficient`](https://github.com/ZenzerJs/shan-transversal-r9/blob/9161c3dc622752c6e7c77e8121e587ff148d7f6a/lean/src/RankNineCoefficientFinal22.lean) |

The rank-nine overview leaves finite checks to the accompanying Lean project. We compared the statements of both projects without rebuilding them. Neither proof is used here.

[Alfaro and Vázquez-Ávila, Theorem 3.1, p. 64](https://www.dmlett.com/archive/DML20_v3_p61_66.pdf#page=4) state the inequality when $\tau=r$. We do not rely on that argument. The example after [Barát, Corollary 7.5](https://arxiv.org/pdf/2011.04444v1#page=12) has $\tau=r=6$ and maximum degree five. It contradicts the degree assertion in Lemma 3.1 of the journal paper and still satisfies the inequality.

## Lean statement

[Challenge.lean](Challenge.lean) gives the independent statement with a deliberate proof stub. The solution imports the [library](ShanLinear.lean) independently. Finite sets of finite sets exclude repeated edges. The whole vertex type is finite. The lower bound quantifies over every transversal, and all arithmetic is over natural numbers.

## Provenance

| Files | Source and changes |
|---|---|
| Lean sources and companion proof | Written for this project. Shan posed the question. This project supplies the counterexample. No vendored proofs. |
| Lake files and comparator configuration | Based on [perfect-matching-diameter](https://github.com/wispiANt/lean-proofs/tree/38d67714853f76063e81831c9ba1c70c79833a7e/perfect-matching-diameter), Apache-2.0, with project and target names changed. |
| Imports | [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), Apache-2.0. Finite sets, permutations, modular arithmetic and tactics. |

The Apache-2.0 license is at the [repository root](https://github.com/wispiANt/lean-proofs).

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.

## Verify

Use Lean v4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Start in this folder and fetch the cache.

```sh
lake exe cache get
```

From the [repository root](https://github.com/wispiANt/lean-proofs) on Linux with Bubblewrap, Python with PyYAML and Ruby, check the standalone Challenge before building the full project.

```sh
python3 -I scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb shan-linear/formalization.yaml
scripts/check-challenge.sh shan-linear
(cd shan-linear && lake build)
python3 -I scripts/axiom-probe.py shan-linear
scripts/verify-comparator.sh shan-linear
```
