# Maximum diversity of intersecting families for n ≥ 4k

[Frankl and Wang, *On the C-diversity of intersecting hypergraphs*, Conjecture 5.2, p. 15](https://arxiv.org/pdf/2308.14028v2#page=15) (v1 submitted 27 August 2023, v2 submitted 10 December 2024, published as [*On the C-diversity of intersecting k-graphs*, European Journal of Combinatorics **130** (December 2025), 104199](https://doi.org/10.1016/j.ejc.2025.104199)) write

> **Conjecture 5.2.** Suppose that $\mathcal F\subset\binom{[n]}{k}$ is intersecting. If $n>4k$, then
> $$\gamma(\mathcal F)\le\binom{n-3}{k-2}.$$

Diversity is the size of the family minus its largest point degree. Equivalently it is the smallest number of members avoiding a point.

## Results

For every intersecting family of $k$-subsets of `Fin n`, with $k\ge2$ and $n\ge4k$,

* `FranklWang.franklWang` proves the displayed inequality, including the endpoint.
* `FranklWang.franklWang_equality` proves equality if and only if there is a triple $X$ such that every member meets $X$ at least twice and every $k$-set meeting $X$ exactly twice is a member. Any selection of the sets containing all three points is allowed.

The equality statement extends [Theorem 1.6, p. 2](https://arxiv.org/pdf/2308.14028v2#page=2). Conjecture 5.2 itself asks only for the strict-range inequality.

## Prior work as of 16 December 2026

[Lemons and Palmer](https://doi.org/10.1007/s00373-008-0793-9) determined the maximum and all extremizers for $n\ge6k^3$. Frankl proved the bound for $n\ge6k^2$ and later for $n>72k$ ([Zhang, pp. 2, 15](https://arxiv.org/pdf/2612.08871v1#page=2)). [Kupavskii, Theorem 2](https://arxiv.org/pdf/1709.02829v2#page=2) proved it for $n>Ck$ for an absolute constant $C$. At equality, every member meets a fixed triple at least twice. Counting members avoiding each triple point then forces every exact-two set. For fixed $k\ge3$ and sufficiently large $n$, [Magnan, Palmer and Wood, Theorem 2](https://arxiv.org/pdf/2306.00384v1#page=3) give both inclusions at weight one. [Patkós, Theorem 1.5(1)](https://arxiv.org/pdf/2501.02596v2#page=3) recovers the bound for fixed $k\ge2$ and sufficiently large $n$ at $p=0$.

Frankl and Wang state the inequality for $n>36k$ in [*Improved bounds on the maximum diversity of intersecting families*, Theorem 1.6, p. 4](https://arxiv.org/pdf/2304.11089#page=4). Their [later Theorem 1.6, p. 2](https://arxiv.org/pdf/2308.14028v2#page=2) explicitly includes the equality equivalence and attributes it to the earlier work. At equality, taking $d=36$ and $\alpha=0$ in [Theorem 1.10, p. 3](https://arxiv.org/pdf/2308.14028v2#page=3) makes both error bounds vanish even at $n=36k$. The converse follows by counting degrees.

[Zhang, Theorem 1.3(5), p. 2 and reference 11, p. 15](https://arxiv.org/pdf/2612.08871v1#page=2) reports the inequality for $n>10k$ from Frankl and Wang, *The maximum diversity of intersecting families*, October 2026, Theorem 1.4. We have only Zhang's account and could not check whether that preprint treats equality.

**[Leilei Zhang, 5 December 2026, Theorem 1.4, p. 2](https://arxiv.org/pdf/2612.08871v1#page=2) already proves both conclusions for $k\ge2$, $n\ge4k$ and $n\ge6000$.** This includes every case $k\ge1500$ here.

The gap between these general sufficient conditions is $4k\le n\le\min(10k,5999)$ for the inequality and $4k\le n\le\min(36k-1,5999)$ for the directly checked equality results. Conjecture 5.2 excludes $n=4k$. The deduction below narrows the equality range to $4k\le n\le\min(10k+10,5999)$. These comparisons do not imply that each instance was open. For example, [Frankl and Wang, Fact 1.4](https://arxiv.org/pdf/2304.11089#page=3) prove the inequality for initial intersecting families when $n>3k-2$. For arbitrary families the proposed threshold $n>3k$ has counterexamples (Zhang, p. 2). We do not determine the optimal threshold.

### Consequences of prior results

Write $M=\binom{n-3}{k-2}$. Suppose diversity is $M$ and $n>10(k+1)$. The family of all $(k+1)$-sets containing a member is intersecting. For each point, complement the members avoiding it on the other $n-1$ points. This gives at least $\binom{n-3}{r}$ sets of rank $r=n-1-k$. Their lower shadow counts the enlarged family's members avoiding that point. By [Kruskal–Katona and uniqueness, Serra and Vena, Theorems 1–2, pp. 2–3](https://arxiv.org/pdf/2305.10152v1#page=2), its size is at least $\binom{n-3}{r-1}$. Equality requires a complete $r$-layer on $n-3$ points, since any additional set enlarges its shadow.

The reported inequality at rank $k+1$ forces equality for some point. The original members avoiding it are therefore all $k$-sets on the remaining points containing a fixed pair. Every member through the point meets that pair, since otherwise it misses one of those avoiders. Counting avoiders of each point of the pair forces the remaining exact-two sets.

For a two-point cover, the two families obtained by taking members containing just one cover point and deleting that point are cross-intersecting on $n-2$ points. If diversity is at least $M$, each has size at least $M$. [Chang, Liu and Liu, Theorem 1.8](https://arxiv.org/pdf/2607.21589v2#page=5) with two ranks $k-1$ forces both to be full stars with a common center. This gives the triple, and counting members avoiding its center forces the remaining exact-two sets and equality.

Every member covers the family, so diversity is at most $(1-1/k)|\mathcal F|$. Rank two always has a two-point cover. Without such a cover at rank three, applying Lin, Frankl and Wu's $m(3,3)=121$ to two copies ([Ramos, Hulak and de Queiroz, p. 1](https://arxiv.org/pdf/2609.26206v1#page=1)) gives at most eleven members, hence diversity below $M$. For $k\ge4$ without a two-point cover, [Frankl and Wang, (1.5) and Theorems 1.8–1.9](https://arxiv.org/pdf/2605.08603v1#page=3) bound the size by $|G(n,k)|$. Thus $(k-1)|G(n,k)|<kM$ suffices to exclude equality and any larger diversity in this case. For example, $|G(24,4)|=243$ and $M=210$.

The [8 September 2026 SCOPE statement](https://github.com/SCOPE-Science/SCOPE2026/blob/448d793ac7c89e74415dd4c5bd1f64375a770a54/2026/09/08/011/SLOGAN.txt) reports the maximum for triples on 9–13 points, overlapping here at 12 and 13, without claiming uniqueness. A [10 December 2026 catalogue entry, 25428](https://github.com/lluiseriksson/frontier-knowledge-hub/blob/0c3830dddaf57d298f785228e2ee1cbacb7897f1/README.md) reports checks for a three-point construction and auxiliary inequalities. It makes no claim of a universal bound or necessity at equality.

## Proof in this package

The [proof](informal-proof.md) adapts Zhang's spectral argument. It strengthens the shadow estimate by projecting away the next indicator before bounding the residual. It verifies finite recurrences below 200 and a polynomial induction from 200 onwards. It does not assume Zhang's large-size theorem. It proves the common-point and avoidance consequence of [Frankl and Kupavskii, Theorem 3, p. 2](https://arxiv.org/pdf/1811.01111v1#page=2) for cross-intersecting links. In `OrdinaryDiversity/Spectrum.lean`, Mathlib’s `card_filter_powersetCard_subset` counts fixed-size subsets containing a prescribed subset. In `OrdinaryDiversity/Disjoint.lean`, the count of fixed-size subsets with a prescribed intersection size comes from `card_filter_powersetCard_card_inter` in [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti/tree/9344511afb6d204327e2433f80dda28741d554a7), imported via `TauCeti.Data.Finset.Powerset`. This package derives the containment filtration, disjointness spectrum and adjacent-layer norm identity locally.

## Checking the proof

Use the recorded versions and committed manifest. Build the project, check the axioms of both declarations and compare them with the two targets in [Challenge.lean](Challenge.lean). [Solution.lean](Solution.lean) imports the proof independently. The only allowed axioms are `propext`, `Quot.sound` and `Classical.choice`. The integer witnesses and subdivision trees are included.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

AI review covered the formal proof and related literature.

No human mathematical review is claimed.

[Repository root](../)
