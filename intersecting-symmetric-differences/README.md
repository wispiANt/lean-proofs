# Symmetric differences of intersecting families

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

AI review covered the formal proof and related literature.

No human mathematical review is claimed.

## Problem and result

Peter Frankl, Sergei Kiselev and Andrey Kupavskii, [*Best possible bounds on the number of distinct differences in intersecting families*](https://arxiv.org/pdf/2106.05355v2#page=11), write in §6, p. 11 of the preprint (arXiv v2 submitted 10 August 2022, published in [European Journal of Combinatorics 107 (2023), 103601](https://doi.org/10.1016/j.ejc.2022.103601))

> **Conjecture 17.** For any intersecting family $\mathcal F$, $n > 10k$, we have
>
> $$|\mathcal{SD}(\mathcal F)| \leqslant \sum_{0\leqslant\ell<k}\binom{n-1}{2\ell}.\tag{22}$$

In §1, p. 1, the authors take integers $n\ge k\ge1$, set $[n]=\{1,\ldots,n\}$ and thereafter assume $n\ge2k$. An intersecting family $\mathcal F\subseteq\binom{[n]}k$ satisfies $A\cap B\ne\varnothing$ for all $A,B\in\mathcal F$, including $A=B$. A full star $\mathcal S_x$ consists of all $k$-sets containing $x$. In §6, p. 11, $\mathcal{SD}(\mathcal F)=\{A\triangle B:A,B\in\mathcal F\}$ allows equal witnesses and counts each difference once.

* `fkk_bound` proves (22) for $n\ge 10k$, including the endpoint. At rank zero self-intersection forces the family to be empty.
* `fkk_equality_iff` characterizes sharpness throughout that range for $k\ge1$. Equality holds precisely when some $x$ satisfies $\mathcal F\subseteq\mathcal S_x$ and $\mathcal{SD}(\mathcal F)=\mathcal{SD}(\mathcal S_x)$. In particular every full star attains the bound.

## Prior results

Frankl, Kiselev and Kupavskii consider ordinary differences $A\setminus B$ in Theorems 5 and 6 (p. 2). For $k\ge50$ and $n\ge50k\ln k$ only full stars maximize their number. For fixed $2<c<4$, $n=ck$ and sufficiently large $k$, examples exceed the ordinary star bound. Proposition 7 gives the ordinary bound for $n\ge3k$ and $|\mathcal F|\le\binom{n-1}{k-1}/(2k)$.

In §6, p. 11, they give the full-star count for symmetric differences and state that (22) follows by analogy for $n>3k^2$, without a detailed proof or an equality criterion. For $n>Ck\ln k$ they also state that a maximizer of size greater than $n^{-100}\binom nk$ has diversity below that threshold. They leave the size hypothesis unresolved.

Lihua Feng, Zejun Huang, Qifan Wang and Yongjiang Wu, [*Improved bound on symmetric differences of intersecting families*](https://arxiv.org/pdf/2606.20043v2#page=2), v2, 26 June 2026, Theorem 1.2, prove both the bound and the equality criterion for $k\ge50$ and $n\ge100k\ln k$. They express the second condition by equal cardinalities, which is equivalent under star containment. Their Conjecture 1.1 gives the full strict range.

Relative to Theorem 1.2, the additional equality ranges are $1\le k<50$ with $n\ge10k$ and $k\ge50$ with $10k\le n<100k\ln k$. For the bound alone, the earlier observation for $n>3k^2$ leaves only the part of those ranges with $n\le3k^2$. Conjecture 17 asks for the bound at $n>10k$. The endpoint $n=10k$ and the equality characterization go beyond that request. This comparison makes no novelty claim for individual small cases.

The literature reviews through 16 December 2026 found no separate resolution of the full conjecture or equality theorem covering a wider range than Theorem 1.2 in the records checked. No priority claim is made.

## Sources and reuse

Feng et al. (§§3–4, pp. 5–6 and 12) partition top differences avoiding a fixed member of an auxiliary family by an assigned point. Distinct classes cross-intersect, and grouping classes yields a large class. We apply this strategy to all top differences, coloring each by the unique common point of a chosen witnessing pair. Disjoint top differences must have the same color. A shadow estimate and a double count over all differences containing one point then force a star. See the [informal proof](informal-proof.md).

[Formal Papers 2026](https://github.com/google-deepmind/formal-papers-2026/blob/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2606.20043/Papers/arxiv_2606_20043/Defs.lean) formalizes Feng et al.’s Theorem 1.2. The [Apache 2.0 license](LICENSE) accompanies the reused code.

| Files | Source and changes | License |
| --- | --- | --- |
| `Challenge.lean`, `Solution.lean` | Retain `fullStar` and `symmDiffSet` from [`Defs.lean`](https://github.com/google-deepmind/formal-papers-2026/blob/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2606.20043/Papers/arxiv_2606_20043/Defs.lean). We extend [`fkkConjecture`](https://github.com/google-deepmind/formal-papers-2026/blob/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2606.20043/Papers/arxiv_2606_20043/Defs.lean#L300-L305) from $10k<n$ to $10k\le n$ and state equality separately. | Apache-2.0 |
| `Solution.lean` | Also reuses `levelSlice`, unfolding, membership, monotonicity and size lemmas, the full-star count with its padding proof, the even-size argument, the decomposition into even levels and the level bound from the same file. We regrouped the excerpts and reduced the imports. | Apache-2.0 |
| Project configuration | Adapted from [wispiANt/lean-proofs, `erdos-matching-three`](https://github.com/wispiANt/lean-proofs/tree/887d2d58d2833728642036324a6c688a1ec9da48/erdos-matching-three) for this package. | Apache-2.0 |

Both cited preprints are [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The quotation is re-typeset. The earlier formalization translates statements and proofs from Feng et al. No endorsement is implied.

## Checking

Build the default targets in this directory and compare the two declarations listed in `comparator.json`. Both are in `Papers.arxiv_2606_20043`. The challenge has two intentional placeholders. The solution has none. Inspect each solution declaration's axiom dependencies against `propext`, `Classical.choice` and `Quot.sound`.

[Repository root](../)
