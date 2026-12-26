# Exact Karp–Sipser bounds and giant core parity

What does leaf removal tell us about a sparse random graph? This Lean 4 project proves the two exact bounds and the giant-component parity prediction posed by Margalit Glasgow, Matthew Kwan, Ashwin Sah and Mehtaab Sawhney in [*The exact rank of sparse random graphs*, arXiv:2303.05435v1, §13.1, p. 42](https://arxiv.org/pdf/2303.05435v1#page=42).

Choose a vertex of degree one, delete it with its neighbour and repeat until no leaf remains. Count the remaining isolates, then discard them. The non-isolated vertices left at that point form the **Karp–Sipser core**. Write $i$ for the isolate count or $i_1,i_2$ for the counts by side in a bipartite graph. Each result holds simultaneously for every completed peeling order.

## Results

Each edge is present independently with probability $c/n$. The ordinary graph has $n$ vertices and no loops. The bipartite graph has $n$ vertices on each side. All limits are as $n$ tends to infinity with $c$ fixed.

| Comparator target in the KarpSipser namespace | Hypotheses | Conclusion |
|---|---|---|
| `bipartite_matching` | $c ≥ 0$, $c ≠ e$ | With high probability the maximum bipartite matching has $n-\max(i_1,i_2)$ edges. |
| `ordinary_coverage` | $c ≥ 0$, $c ≠ e$ | With high probability the maximum number of vertices covered by disjoint edges and cycles in the ordinary graph is $n-i$. |
| `giant_order_parity` | $c>e$ | In the ordinary graph the order of the giant core component is even with limiting probability $1/2$ and odd with limiting probability $1/2$. |
| `positive_core_density` | $c>e$ | The live core fraction converges in probability to a positive constant. |
| `parity_cycle_independence` | $c>e$ | The largest component parity approaches an independent fair bit jointly with the two cycle counts in total variation. |

More precisely, there is a constant $d>0$ such that for every $ε>0$ and either residue $b$ modulo two, the following joint event has limiting probability $1/2$. The largest component has at least $dn$ vertices, contains strictly more than half of the live core, leaves at most $εn$ live vertices outside it, and has order congruent to $b$. The strict majority ensures uniqueness. Adding the two disjoint probabilities gives the giant event with high probability.

The independence assertion in §13.1 concerns the pair consisting of the isolated odd cycle count in the core and the special-cycle count. We cover both the literal $s(G)$ and the core statistic $s(\mathrm{core}(G))$. Each isolated special cycle counts twice. [KarpSipserJoint.lean](KarpSipserJoint.lean) gives the uniform event bound and a version requiring a unique giant. The comparison law keeps the actual pair distribution at each $n$.

An isolated odd cycle can change the parity of the entire core. The proof switches the order of the largest component directly. It bounds the contribution from all other components together, including isolated cycles. There is no claim of independence between the two counts, a rank discrepancy law, a bound on the number of odd cycles used for coverage, or a result at $c=e$.

## Reading the formalization

[Challenge.lean](Challenge.lean) gives the definitions and five statements in isolation. Its five intentional proof placeholders are confined to that file. [Solution.lean](Solution.lean) proves the targets from the library. [The proof guide](informal-proof.md) maps the argument to its main declarations.

* **Graph laws.** The bipartite sum uses one coordinate for each row-column pair. The ordinary sum uses one coordinate for each unordered pair of different labels. The first two statements cap the probability at one for small $n$. The last three use the literal expression $c/n$ throughout. All five use ordinary Bernoulli probabilities once $n>c$.
* **Peeling.** Deletions erase incident edges and keep labels. After $k$ steps the isolate counts exclude $k$ removed labels on each side, or $2k$ labels in the ordinary model. Terminal runs exist. Their final edge sets and step counts are independent of the choices.
* **Coverage.** A permutation on a subset moves each vertex to an adjacent vertex. Its two-element orbits encode single edges. Its longer orbits encode simple cycles. Orienting cycles and doubling single edges gives the converse.
* **Component order.** The maximum counts live vertices reachable by a finite walk from one label. It is zero for the empty core. The strict majority condition excludes this case from the parity event.

## Supporting core-size theorem

[CoreOrder.lean](CoreOrder.lean) proves the vertex-count part of [Lemma 4.3(A), p. 13](https://arxiv.org/pdf/2303.05435v1#page=13). For fixed $c>e$, the fraction of vertices in the live core converges in probability to a positive constant. The proof uses the finite-depth estimates already developed for parity. The parity and matching results do not depend on this additional theorem.

## Source and provenance

The paper supplies the models in [Theorem 1.2](https://arxiv.org/pdf/2303.05435v1#page=4), the [peeling and cycle conventions](https://arxiv.org/pdf/2303.05435v1#page=5) and the upper bounds in [Corollary 5.2](https://arxiv.org/pdf/2303.05435v1#page=15). Section 13.1 asks about equality in Corollary 5.2(B), equality in the upper bound for $σ$ in Corollary 5.2(A) (referred to as (A2) in §13.1), and giant component parity. All locators refer to version 1. The proofs do not assume the paper's rank results. The authors assert independence in prose and predict fair parity. Mathematical and formal priority remain unsettled.

The positive density statement is established mathematics. See also Glasgow, Kwan, Sah and Sawhney, [Theorem 2.2](https://arxiv.org/pdf/2402.05851v2#page=3). Below $e$, the two exact bounds follow from the core description and peeling identities in Lemmas 4.4 and 5.1 of the source. Every remaining cycle can be covered, and every bipartite cycle has a perfect matching. The Lean proofs cover the subcritical and supercritical ranges.

For the ordinary case, §13.1 points to the methods of [Frieze and Pittel](https://doi.org/10.1007/978-3-0348-7915-6_11). The [review of their Theorem 2](https://zbmath.org/1055.05135) describes a matching formula that can leave an extra unmatched vertex when the remainder has odd order. The formula alone does not exhibit a covering in that case. [Frieze's bipartite result](https://doi.org/10.1002/rsa.20044) concerns a balanced minimum-degree model. The sides after peeling may have different sizes. These comparisons rely on the review and abstract. We could not verify the full chapter or the journal version of §13.1. We make no claim of priority for either the mathematics or the formalization.

| Material | Origin and changes | Licence |
|---|---|---|
| Lean proof modules, Challenge and Solution | Project code. Challenge repeats the definitions needed for the statements. Solution uses the proof library. | [Apache-2.0](../LICENSE) |
| Imported mathematical library | [Mathlib at b19a33db3379b26e9dd8e640ee93c4f0548fca0a](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a), used as a Lake dependency. | [Apache-2.0](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/LICENSE) |

## Verify

Use `leanprover/lean4:v4.37.0` and the Mathlib commit above, pinned in [lake-manifest.json](lake-manifest.json). From this folder run

```sh
lake exe cache get
lake build
```

From the [repository root](../) with the repository's verification dependencies available, run

```sh
bash scripts/check-challenge.sh karp-sipser
bash scripts/verify-comparator.sh karp-sipser
```

The first script checks the standalone statements without project imports. The second uses [comparator.json](comparator.json) to compare the Solution declarations with Challenge and replay the proofs. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. See [formalization.yaml](formalization.yaml) for the statement mapping.

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent reviewers compared all five statements and their definitions with the source, examined the main proof arguments and checked the verification logs. They sampled supporting proofs. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.
