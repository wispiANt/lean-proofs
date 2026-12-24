# Monochromatic component covers of complete multipartite graphs

How many monochromatic components can it take to cover a complete graph with edges inside its parts removed? Let $f(k,r)$ be the worst minimum over finite hosts with $k$ nonempty parts and $r$ available colors. Write $g(k,r)$ for the same quantity when each vertex sees every color. Components include isolates. Different components of one color can be chosen together.

For any sequence $k=k(r)\ge 2$,

$$
 g(k,r)/r\to 2 \quad\Longleftrightarrow\quad
 f(k,r)/r\to 2 \quad\Longleftrightarrow\quad \log k=o(r).
$$

This answers the leading-constant question within [DeBiasio, Kamel, McCourt and Sheats, Problem 20, p. 9](https://doi.org/10.37236/9914), also [Problem 2.13, p. 8 of the preprint](https://arxiv.org/pdf/2009.07239v3#page=8). The transition is our formulation. The paper explicitly highlights three parts and four colors. Here is the full unrestricted four-color row.

| Parts | Maximum | Lower example | Upper proof |
|---|---:|---|---|
| 2 | 6 | Three positions and 24 permutations | Six-component argument |
| 3 | 5 | 14 vertices in parts of sizes 10, 2 and 2 | Six anchors |
| 4 or more | 4 | Four stars | Seven anchors for four parts, then merge |

[Chen, Fujita, Gyárfás, Lehel and Tóth](https://arxiv.org/pdf/1212.6861v1) proved the biclique entry in Theorem 1. Their Proposition 1 credits the permutation example to Gyárfás (1977). We give local proofs. No spanning claim is made for the 14-vertex example.

The [registered biclique result](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000274&version=1) gives the two-part bound without a spanning assumption and eventual equality for finite spanning colorings. Here the number of parts varies.

## Reading the results

The eight declarations in [Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean) are in the namespace `Gap.Answer`. The [graph definitions](Multipartite/Graph.lean) use a surjective part map, a symmetric total color function whose values within a part are ignored, and reflexive transitive closure. A component is named by a color and one vertex. Duplicate names for one component cannot improve a minimum. [Maximum.lean](Multipartite/Maximum.lean) proves attainment, including for spanning colorings.

* `spanningLower` gives, for each positive ε, a positive c and examples of cost at least (2−ε)r for all sufficiently large r and all 2 ≤ k ≤ exp(cr).
* `exponentialUpper` gives, for each positive c, a positive ε saving throughout k ≥ exp(cr) for sufficiently large r, with no spanning restriction.
* `endpointCover` gives 2r−1 for k, r ≥ 2 by extending the two-endpoint argument on p. 9 to all part counts. `sharpTransition` gives both equivalences through a Boolean parameter.
* `bothDiagonals` covers k = r and k = r+1. `shiftedNegations` gives spanning counterexamples for all sufficiently large journal indices, with r−1 colors and respectively r and r−1 parts.
* `threeParts` isolates the highlighted case. `fourColors` gives both bounds for the row.

The negations apply to the multipartite clauses of Conjectures 9 and 10. At journal index 5, both clauses hold by the five-part and four-part cases of `fourColors`, respectively. We make no claim here about their complete-graph consequences, a general finite formula or the optimal constant at a specified positive exponential rate. Earlier qualitative implications of the Ryser counterexamples are explained in the [proof](informal-proof.md).

## Verify

Use Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Run `lake exe cache get` and `lake build` from this directory. The largest certificate checks can take several minutes. For a memory-constrained build, first build `Multipartite.Data43` and `Multipartite.Data42` in separate Lake invocations. Run `lake comparator` to compare the eight declarations. On four CPUs the bundled con-ron kernel can require more than 13 GB. Passing `--jobs=1` to con-ron reduces parallelism for a local diagnostic. The repository verification script uses its default worker count. The [repository root](https://github.com/wispiANt/lean-proofs) verification commands are `python3 -I scripts/check-lean-sources.py` and `scripts/verify-comparator.sh multipartite-gap`.

The challenge is self-contained. It imports only Mathlib, repeats verbatim and in order the definition modules [Graph.lean](Multipartite/Graph.lean) and [Statements.lean](Multipartite/Statements.lean), and states the eight declarations with `sorry`. Both definition modules contain no proofs. The solution imports the local library and never the challenge. Every other Lean file is hole-free.

## Provenance

| Files | Source and scope |
|---|---|
| Lean modules other than generated data | Local proofs. The two-part result and permutation construction follow the cited biclique paper. The problem and endpoint argument are from DeBiasio et al. |
| `Multipartite/Data*.lean` | Run `python3 -B generate.py` with Python 3.10+ from this directory. The inputs are the five part and overlap pairs in the script. Lean verifies coverage and each test. |
| `Multipartite/Mask.lean` | The ith literal has bit n set precisely when the ith base-nine digit of n is zero, for 0 ≤ n < 6561. The module proves the property. |
| Dependencies | [Lean](https://github.com/leanprover/lean4/tree/v4.36.0) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), Apache-2.0. No external Lean files vendored. |

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.
