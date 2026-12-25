# A counterexample at the exact tripartite triangle threshold

For every odd natural number q, there is a balanced tripartite graph with 4q vertices per part and exactly 3q neighbours per vertex in each other part that has no triangle decomposition. This includes q = 1. The two degrees at each vertex agree, so the graph is triangle-divisible.

* [TripartiteNW.family](Solution.lean) proves this construction.
* [TripartiteNW.disproof](Solution.lean) refutes the r = 3 case of [Barber, Kühn, Lo, Osthus and Taylor, Conjecture 1.3, p. 2](https://arxiv.org/abs/1603.01043v1). The authors describe the conjecture as implicit in earlier work of Gustavsson. The family defeats every proposed lower cutoff for n.

[Delcourt, Henderson, Lesgourgues and Postle, Conjecture 1.5, p. 3](https://arxiv.org/abs/2508.20819v2) and [Allsop, Bowtell, Lesgourgues and Petrova, Conjecture 1.1, p. 2](https://arxiv.org/abs/2609.37877v1) give the triangle statement. The former paper already treats r ≥ 4 in Theorem 1.7. The [proof](informal-proof.md) transfers the ordinary-graph congruence of [Delcourt and Postle, Lemma 13.20 (iii′), p. 82](https://arxiv.org/abs/2606.11178v1) to three parts. Priority for the tripartite result is unknown.

For every fixed ε > 0, these examples fall below the degree hypothesis (3/4 + ε)n. Whether that hypothesis suffices for all sufficiently large n is outside the scope of this proof. The examples do not refute the Daykin–Häggkvist conjecture on partial Latin squares, which requires a triangle decomposition of the tripartite complement. We make no claim for other orders or for fractional decompositions.

## Related results

Barber et al., Proposition 3.1, split each part into halves and count edges within the halves to obtain examples one neighbour below the bound. Allsop et al., Proposition 1.5 and §5, use the same weights +2 and −1 as the first weight in our proof. They credit the construction to [Wanless, Theorem 2, Case 1](https://doi.org/10.37236/1629). Their extra deleted triangle lowers the minimum partite degree to 3n/4 − 1. At equality the first weight forces every triangle in a decomposition to cross the cut. The second weight then gives a contradiction modulo four.

## Encoding and provenance

Each vertex has a part and an index. An r-clique uses one index in each part since no two of its vertices can be in the same part. A finite set of such functions covers each edge uniquely. The degree test uses integer multiplication to preserve equality at the threshold.

| Files | Origin |
| --- | --- |
| Challenge.lean | Self-contained statements with two deliberate proof placeholders |
| Solution.lean | New Lean proofs using Lean and Mathlib, with the mathematical sources above |
| Lake files and comparator.json | Project configuration adapted from the repository package layout |

## Verify

Use Lean v4.35.0-rc2 and Mathlib v4.35.0-rc2 at `065356127b1dc0016f66b7283ce0ce2c4055aa55`. From this folder run

```sh
lake exe cache get
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs), run

```sh
scripts/check-challenge.sh tripartite-nw
scripts/verify-comparator.sh tripartite-nw
```

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development. No human mathematical review is claimed.
