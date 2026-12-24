# Mean vacancy of a uniformly random matching in a regular linear hypergraph

**Theorem.** Fix k ≥ 3. Let H be a d-regular linear k-uniform hypergraph on n vertices (two distinct edges share at most one vertex), let M be chosen uniformly among **all** matchings of H, the empty matching included, and let U(H) be the set of vertices M leaves uncovered. Then, uniformly over all such H of every order n,

    E|U(H)| = (1 + o_d(1)) n d^(-1/k)   as d → ∞.

More precisely, there is a constant C = C(k) such that for all large d and every such H,

    |E|U(H)| − n d^(-1/k)| ≤ C ρ_d · n d^(-1/k),   ρ_d = d^(-1/12) log d (k = 3),   ρ_d = d^(-1/(2k(k−1))) (k ≥ 4).

The proof goes through the weighted count Z_H(z) = Σ_M z^|M|: for every compact interval [lo, hi] ⊂ (0, ∞) there is C = C(k, lo, hi) such that for all large d, every such H of every order n, and every z ∈ [lo, hi],

    |log Z_H(z) − n ((log(zd) − k + 1)/k + (zd)^(-1/k))| ≤ C n B_d,

with B_d = d^(-1/2) log² d for k = 3 and B_d = d^(-1/(k−1)) for k ≥ 4. In both cases B_d = o(d^(-1/k)), so the error is below the correction term n (zd)^(-1/k).

**Source.** Question 9.2 of Hyunwoo Lee, [*Matching statistics in regular hypergraphs and applications*](https://arxiv.org/pdf/2611.17197v1#page=56), arXiv:2611.17197v1 (2026), §9 "Concluding remarks", p. 56:

> For each fixed k ≥ 3, is E[|U(H)|] = (1 + o_d(1)) n d^(−1/k) valid uniformly over all n-vertex d-regular linear k-uniform hypergraphs as d → ∞, with no restriction on n?

The package answers it affirmatively. Lee proves the weighted count (Theorem 1.1, the linear case of Theorem 1.6) and the mean (Theorem 1.7(a)) when d ≥ n^ε for a fixed ε > 0, with errors tending to zero as n → ∞; Theorem 1.7 also gives L² concentration and large deviations, which this package does not formalize. The question asks whether the mean needs any relation between d and n. Earlier bounds without that restriction include E|U(H)| = o_d(n), recorded by J. Kahn and J. H. Kim (Combinatorica 18 (1998), p. 204, crediting A. Johansson, as cited by Lee, p. 5, and Gupta, p. 2) and also following from A. S. Asratian and N. N. Kuzjurin (Discrete Math. 207 (1999)), and A. Gupta's rate E|U(H)|/n ≤ (max{3, k−1} + o_d(1)) log log d / log d (arXiv:2609.26133v1). Lee notes that even E|U(H)| = O_k(n d^(-1/k)) would substantially strengthen these. The question is the averaged form of Kahn's conjecture (ICM 1994; *The Mathematics of Paul Erdős I*, 1997; Conjecture 1.2 in Lee's paper) that every vertex is uncovered with probability (1 + o_d(1)) d^(-1/k). Lee (Forum Math. Sigma 14 (2026) e117) disproved that pointwise form for every k ≥ 3, with examples whose order is very large compared with the degree; the averaged result here says nothing about individual vertices. A manuscript dated December 10, 2026, [Order-uniform sharp matching pressure in low-codegree regular hypergraphs](https://github.com/FlareZ123/sniper/blob/d95f8ec9fb25a0ebc7eca67d1c0cf4bebc1063a4/problems/lee-order-uniform-hypergraph-vacancy/im-results/equal-hazard-pressure-agent81.md#L5-L29), gives a proposed proof of the all-order weighted asymptotic and Question 9.2 by a different method. Its theorem covers maximum pair-codegree at most d^γ for fixed 0 ≤ γ < 1/k. We make no priority claim.

**Proof idea.** The proof adapts Lee's method (greedy stages that stop when half the vertices remain, regular completions, and an upper bound that fixes the uncovered set and then counts perfect matchings of the rest), replacing each probabilistic or entropy step by a deterministic count over finite families. See [the informal proof](informal-proof.md).

1. *Lower bound.* Start a stage with N vertices and degree D. Choose a target size m ≤ N/(2k). For sufficiently large D, whenever the shifted energy X (the sum of squared live-degree deviations plus ND) is below 2 exp(K) ND at a prefix of size less than m, its average after the next edge choice is at most (1 + K/N) X, where K depends only on k. The number of size-m matchings with final X ≤ 2 exp(K) ND is at least half of an explicit product of edge-count lower bounds (`Lee.good_count`).
2. *Completion.* These endpoints are nearly regular; pruning excess edges and adding grid gadgets on [R]^q makes them exactly regular and linear (`Lee.prune`, `Lee.Completion.regular`), and the partition function of a union is at most the product (`Lee.Z_union`). Splitting the activity between a prefix and its continuation (`Lee.prefix_weight`) and iterating over halving stages gives the lower bound for log Z (`Lee.uniform_lower`).
3. *Upper bound.* Fix the uncovered set W. A one-block induction on the normalized number of alternative edges bounds the number of perfect matchings of the rest (`Lee.perfect_mass`); summing the remaining W-dependent weight by a Hölder inequality over edges (`Lee.binary_holder`, `Lee.vacancy_sum`) gives the upper bound for log Z (`Lee.uniform_upper`). Linearity gives n ≥ d for nonempty H (`Lee.order_ge`), which absorbs the logarithmic boundary terms for every order.
4. *Mean.* The log moment generating function of |U(H)| under the uniform law is a difference of log Z at two activities; the exponential tangent inequality with |t| = √(B_d d^(1/k)) turns the two-sided count into the mean bound (`Lee.quantitative_of_count`, `Lee.asymptotic_of_quantitative`).

**Files.**
- `Challenge.lean`: the definitions (`Regular`, `matchings`, `Z`, `mean`, `scale`, `error`, `pressure`, and the propositions `CountBound`, `VacancyBound`, `Question92`) and the five target statements, with deliberate `sorry` placeholders.
- `Solution.lean`: the same five statements, proved from the library.
- `Lee.lean` and `Lee/`: the proof library. `Lee/Defs.lean` repeats the definitions of `Challenge.lean` verbatim for the library; `Mean` proves the moment generating function step; `Loss`, `Drift`, `Stage`, `Endpoints` and `Good` count good endpoints; `Product`, `PrefixLog`, `Prefix`, `Prune`, `Grid`, `Completion`, `Partition`, `Transfer`, `Half`, `Iteration` and `Rates` give the lower bound; `Exposure`, `Perfect`, `LogError`, `Holder`, `VacancySum`, `Upper` and `Uniform` give the upper bound; `Count` combines them.
- `comparator.json`: the Comparator configuration for the five targets.

The five Comparator targets, all in the namespace `Lee` and all for every k ≥ 3:

| Target | Statement |
|---|---|
| `question_9_2` | `Question92 k`: for every ε > 0, eventually in d, every H gives \|mean − n d^(-1/k)\| ≤ ε n d^(-1/k) |
| `mean_quantitative` | `VacancyBound k`: the same with ε replaced by C √(B_d d^(1/k)) |
| `mean_rate` | the same with ε replaced by C ρ_d, ρ_d = d^(-1/12) log d (k = 3) or d^(-1/(2k(k−1))) (k ≥ 4) |
| `weighted_count` | `CountBound k lo hi` for 0 < lo ≤ hi: \|log Z(z) − n · pressure\| ≤ C n B_d for z ∈ [lo, hi] |
| `weighted_asymptotic` | for 0 < lo ≤ hi and every ε > 0, eventually in d, the same error is at most ε n d^(-1/k) |

How the Lean statement relates to the question: a hypergraph is a finite vertex set `V : Finset α` in any type `α : Type` with decidable equality, and a finset `H` of k-element subsets of `V`, two distinct ones sharing at most one vertex, with every vertex of `V` in exactly d edges. Every finite hypergraph in Question 9.2 has this form. Linearity excludes repeated edges for k ≥ 3. `matchings H` is every pairwise-disjoint subfamily, the empty one included, and `mean V H` is the average over them of the number of uncovered vertices of `V`, that is, E|U(H)| under the uniform law. The degree threshold is chosen before `α`, `V` and `H`, so it is uniform over every order. The inequalities are multiplied through by n d^(-1/k) rather than divided by it, so n = 0 is allowed (both sides are then 0); for n ≥ 1 they are the relative statements above.

## Verify

From this folder, using the pinned toolchain (`leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`, commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`, pinned in `lake-manifest.json`):

```sh
lake exe cache get
lake build
```

The five Solution theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The deliberate `sorry`s are confined to `Challenge.lean`. [Comparator](https://github.com/leanprover/comparator), run with `comparator.json`, checks that `Solution.lean` proves exactly the five Challenge statements with these axioms and replays the proofs with the Lean kernel, NanoDa and con-ron.

Standard project contributors include Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

Standard project reviewers include Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

**Review.** A whole-package Lean and statement read by the Anthropic reviewer, two independent literature and attribution reads by the OpenAI reviewer, and an AI re-read of the whole package; their corrections are applied. There was no human mathematical review. See `formalization.yaml`.

[Repository root](../)
