# (A4) does not give an Ω(p_H) lower bound for 2-colourability of nonclustered 3-uniform hypergraphs

**Theorem.** There is a sequence H of finite, nonempty, simple 3-uniform hypergraphs with v(H) → ∞ that is nonclustered (Δ₁(H) = O(e/v) and Δ₂(H) = o(p_H · e/v), where p_H = (v/e)^{1/2}) and satisfies assumption (A4) with r = 2 (for every fixed k, with probability tending to 1, the random vertex set V_{p_H} contains no set W of at most k vertices such that H[W] is not 2-choosable from two colours), together with probabilities p = o(p_H) at which the induced random subhypergraph H_p = H[V_p] is not 2-colourable with probability tending to 1.

So Ω(p_H) is not a lower bound on the threshold for 2-colourability of this sequence: a threshold p̂ = Ω(p_H) would force P(H_p not 2-colourable) → 0 at every p = o(p̂). This is a negative answer to Problem 2.12 below for s = 3, r = 2.

**Source.** Problem 2.12 of E. Friedgut, E. Kuperwasser, W. Samotij and M. Schacht, [*Sharp thresholds for Ramsey properties*](https://doi.org/10.1017/fms.2026.10178), Forum Math. Sigma 14 (2026), e32 ([arXiv:2207.13982](https://arxiv.org/abs/2207.13982)): "Does assumption (A4), with r = 2, imply that Ω(p_H) is a lower bound on the threshold for r-colourability of every nonclustered sequence of s-uniform hypergraphs, provided that s ⩾ 3?" In arXiv:2207.13982v1 (the only arXiv version) the ending reads "on the threshold for every non-clustered sequence of s-uniform hypergraphs, provided that s = 3?" The journal adds "for r-colourability" and allows s ⩾ 3. The example with s = 3 and r = 2 answers both. The paper's main theorem (Theorem 2.1) proves a sharp threshold under assumptions (A1)–(A5), including vertex-transitivity (A1); Problem 2.12 assumes only nonclusteredness (Definition 2.2) and (A4) (equation (1)). The problem is motivated by Nenadov and Steger (Combin. Probab. Comput. 25 (2016), Lemma 3.1, p. 135) and by Nenadov, Person, Škorić and Steger (J. Combin. Theory Ser. B 124 (2017), Meta-Theorem). The authors suggest strengthening nonclusteredness so that Δ_t ≪ p_H^{t−1} · e/v hides a polynomial factor in v(H), and the journal version adds: "It is not unlikely that one can extend the methods from subsection 7.4 and from the subsequent works [17, 18] to prove the statement under this strengthened assumption." Here [17] is Kuperwasser and Samotij (Combin. Probab. Comput. 33 (2024)) and [18] is Kuperwasser, Samotij and Wigderson (Math. Proc. Cambridge Philos. Soc. 178 (2025)). Our example has no such polynomial saving and is not vertex-transitive; it addresses neither the strengthened version nor a vertex-transitive one.

The construction is elementary and the answer may be folklore. Our literature search (works citing the paper, arXiv, MathOverflow, GitHub, formal-conjecture collections and the Palomar registry, December 2026) found no earlier answer to or formalization of Problem 2.12; this is not a claim of priority. The example does not conflict with the paper's Theorem 1.17 (2-choosability for p ≤ c · v^{−1/2} when Δ₂ = O(1)): here p = 2/t is far above v^{−1/2}.

**Proof idea.**

1. *Tile.* On five vertices a, b, z, u, w take all triples except {a, b, z}. Every proper 2-colouring makes {a, b, z} a colour class, so a and b get the same colour.
2. *Chain.* Link t tiles along x₀, …, x_t and add the triple {x₀, x₁, x_t}. The resulting 4t + 1 vertices are not 2-colourable, but deleting any one vertex makes them 2-colourable.
3. *Padding.* A block is a chain plus a disjoint Latin-square triple system on 3t vertices (t² triples, every degree t, codegrees at most 1). This raises e/v to order t and makes the sequence nonclustered: degrees are at most max(t, 13) and codegrees at most 4.
4. *Family.* H_t is t^(4t+1) disjoint blocks. A vertex sample is 2-colourable exactly when it contains no whole chain, so every set of at most 4t vertices is 2-colourable and the probability in (A4) is 0 once 4t + 1 > k. At p = 2/t some chain survives with probability 1 − (1 − p^(4t+1))^N ≥ 1 − exp(−2^(4t+1)), where N is the number of blocks, while p_H ≥ √(7/(t + 9)); so p = o(p_H).

The obstructions grow (to about log v / log log v vertices), while (A4) controls only sets of bounded size. See [the informal proof](informal-proof.md).

**Files.**
- `Challenge.lean`: the definitions (induced subhypergraphs, proper 2-colourings, 2-choosability from lists in `Bool`, degrees and codegrees, the exact product Bernoulli measure on vertex subsets, nonclusteredness and (A4)) and the statement, with a deliberate proof placeholder.
- `Solution.lean`: the same statement, proved from the library.
- `Friedgut212.lean` and `Friedgut212/`: the proof library. `Defs` repeats the definitions of `Challenge.lean` verbatim; `Basic` builds the family and proves the statement (`Friedgut212.counterexample_proof`).

The Comparator target, in the namespace `Friedgut212`:

| Target | Statement |
|---|---|
| `counterexample` | some `G : ℕ → TripleSystem` has v → ∞, is `Nonclustered` and satisfies `A4`, and some probabilities p n ∈ [0, 1] with p = o(p_H) satisfy `FailsWhp G p` (P(H_p not 2-colourable) → 1) |

**Limits.**
- Only s = 3 and r = 2 are treated; one example at s = 3 answers the question as asked for s ⩾ 3, and as asked in the arXiv version (s = 3).
- The hypergraphs are disjoint unions, not vertex-transitive.
- The minimal obstructions have only logarithmic size and the codegree condition holds with a margin of only √t, so the example does not meet the strengthened (polynomial-saving) condition the authors suggest.
- No threshold is defined in Lean; the statement gives the failure at p = o(p_H) directly. (A4) is stated for every k ≥ 0 (the paper takes k ≥ 1), an equivalent condition since the empty induced hypergraph is 2-choosable.

## Verify

From this folder, using the pinned toolchain (`leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`, commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`, pinned in `lake-manifest.json`):

```sh
lake exe cache get
lake build
```

`Friedgut212.counterexample` in `Solution.lean` depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The deliberate `sorry` is confined to `Challenge.lean`. [Comparator](https://github.com/leanprover/comparator), run with `comparator.json`, checks that `Solution.lean` proves exactly the Challenge statement with these axioms and replays the proof with the Lean kernel, NanoDa and con-ron.

**AI disclosure.** Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

A GPT-6.3 Astra orchestrator directed GPT-6.3 Astra agents, and a Claude Opus 5.5 orchestrator directed Claude Opus 5.5 agents; Claude Opus 5.5 also ported and double-checked the package. GPT-6.3 Astra agents found the construction and wrote the Lean formalization. Claude Opus 5.5 agents reviewed the statement against the journal text and the proof, split the formalization into Challenge and Solution, and wrote the informal proof; Claude Opus 5.5 ported the package to this template, double-checked it (the Lean definitions against the paper, the build, axioms and Comparator) and edited the documents. All reviews, including a whole-package read, were done by AI agents: a Claude Opus 5.5 read of the whole package (statement against the journal and arXiv text, the full Lean proof, the documents; ready) and two GPT-6.3 Astra literature reads, whose corrections are applied here. There was no human review. See `formalization.yaml`.

[Repository root](../)
