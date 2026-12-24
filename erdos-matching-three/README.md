# The Erdős matching conjecture for families with no three pairwise disjoint sets

For $k\ge1$, $n\ge3k$, let $\mathcal F\subseteq\binom{[n]}k$ contain no three pairwise disjoint members. Then

$$
|\mathcal F|\le\max\left\{\binom{3k-1}{k},\ \binom nk-\binom{n-2}k\right\}.
$$

**Equality** has the following complete description.

| Ground set | All maximizers |
|---|---|
| $n=3k$ | All $k$-sets avoiding one fixed point |
| $n\ge3k+1$ | All $k$-sets meeting one fixed pair of distinct points |

Both forms attain the bound in their indicated ranges. For $k=1$ the two numbers coincide and the extremal families consist of two singletons.

Earlier results covered most pairs $(k,n)$. The argument here removes the remaining cutoffs and proves the bound and equality classification for every rank. Its key step is a proof at $n=3k+1$ for all $k$.

## The question

P. Erdős, [*A problem on independent r-tuples*](https://users.renyi.hu/~p_erdos/1965-01.pdf#page=3), Ann. Univ. Sci. Budapest. Eötvös Sect. Math. 8 (1965), 93–95, p. 95, display (9), with mathematical typography transcribed.

> It is not impossible that
>
> $$
> f(n;r,k)=1+\max\left(\binom{rk-1}{r},\ g(n;r,k-1)\right).\tag{9}
> $$
>
> For $r=2$ (9) is implied by (1) and for $k=2$ (9) is proved in [2], but the general case seems elusive.

On p. 93, $f$ is the least edge count forcing the indicated matching, and $g$ counts edges meeting the prescribed points. Taking Erdős’s $k=3$ gives exactly

$$
f(n;r,3)=1+\max\left(\binom{3r-1}r,\ \binom nr-\binom{n-2}r\right).
$$

Subtract one and rename $r$ as $k$ to obtain the bound above. The restriction is $\nu(\mathcal F)\le2$. The classification is additional to (9). The [informal proof](informal-proof.md) follows the formal argument from the partition case through the critical layer $3k+1$ and the induction to larger sets.

## What the previous results cover

Here $s$ denotes the **allowed** matching number, so the forbidden size is $s+1$.

### Partition, graphs and triples

Erdős (1965) proved the formula for sufficiently large $n$ at fixed parameters and recorded the graph case of Erdős–Gallai (1959) on p. 93, (1). At $n=3k$ the partition bound is due to Kleitman (1968) and uniqueness to Frankl (1987). See [Frankl (2017), pp. 2–3](https://users.renyi.hu/~pfrankl/2016-4.pdf#page=3) and [Martin–Patkós (2024), Theorem 1, p. 1](https://arxiv.org/pdf/2404.12971v2#page=1).

For rank three, [Frankl–Rödl–Ruciński (2012), Theorem 1.1](https://doi.org/10.1017/S0963548311000496) cover $n\ge4(s+1)$. [Łuczak–Mieczkowska (2014), Theorem 1, preprint p. 2](https://arxiv.org/pdf/1202.4196v1#page=2) give size and structure for sufficiently large $n$ and $1\le s\le(n-2)/3$. [Frankl, Theorem 1.1, preprint p. 1](https://arxiv.org/pdf/1205.6847v1#page=1) ([published in 2017](https://doi.org/10.1016/j.dam.2016.08.003)) proves the rank-three size formula for all $s$ and $n\ge3s+2$.

### Bounds with parameter restrictions

* [Huang–Loh–Sudakov (2012), Theorem 1.2, preprint p. 2](https://arxiv.org/pdf/1107.5544v2#page=2) use forbidden size $t=s+1<n/(3k^2)$, hence $n>9k^2$ here. [Frankl–Łuczak–Mieczkowska (2012), Theorem 1, p. 2](https://users.renyi.hu/~pfrankl/j101.pdf#page=2) give the star for $k\ge3$, $n>2k^2s/\log k$.
* [Frankl (2013), Theorem 1.1, p. 1069](https://users.renyi.hu/~pfrankl/j103.pdf#page=2) gives the star bound and uniqueness when $\nu=s$ and $n\ge(2s+1)k-s$, hence **$n\ge5k-2$** here. Families with matching number at most one are strictly smaller by Erdős–Ko–Rado. His [near-partition theorem (2017), author version p. 2](https://users.renyi.hu/~pfrankl/2016-4.pdf#page=2) gives clique uniqueness near $(s+1)k$. [Kolupaev–Kupavskii (2022), Theorem 1.1, p. 2](https://arxiv.org/pdf/2206.01526v2#page=2) record the quantitative range $s>k\ge2$, $(s+1)k\le n<(s+1)(k+k^{-2k-1}/2)$. This adds no case for $s=2$.
* [Frankl–Kupavskii (2022), Theorem 1, preprint p. 2](https://arxiv.org/pdf/1806.08855v3#page=2) require sufficiently large $s$ for $n\ge(5k-2)s/3$. Their [stability theorem (2018 version), Theorem 3, p. 4](https://arxiv.org/pdf/1607.06126v3#page=4) applies here for $k\ge3$, $n\ge27k$, $\nu=2$ and no pair covering the family. Their [result on matchings of sizes 3 and 4 (2018), Theorem 1, p. 2](https://arxiv.org/pdf/1701.04107v2#page=2) concerns arbitrary subsets.
* [Bence-Muk, arXiv:2612.18564v1 (11 December 2026), Theorems 1.1 and 1.2, p. 2](https://arxiv.org/pdf/2612.18564v1#page=2) proves the two-star bound **with uniqueness** for $n\ge3k+10\sqrt{k}$ and for $n\ge3k+1$ when $k\ge r_0$. Rank one is elementary. The cutoff is effective but unevaluated. Theorem 1.4 solves the corresponding product-measure problem for $0<p\le1/3$. [Section 11, p. 27](https://arxiv.org/pdf/2612.18564v1#page=27) reduces the remaining uniform bound to $n=3k+1$ across ranks.
* [Iarovikova et al., arXiv:2612.23446v1 (14 December 2026), Theorem 1, p. 3](https://arxiv.org/pdf/2612.23446v1#page=3) give the bound for all matching sizes for $n\ge n_0$ with an absolute threshold, including classification here. Their [Theorem 70, p. 78](https://arxiv.org/pdf/2612.23446v1#page=78) gives both conclusions for all $n\ge3k$ when $k\ge k_0(3)$. [Wen–Lv (15 December 2026), Theorem 1.1, p. 3](https://arxiv.org/pdf/2612.23585v1#page=3) require sufficiently large matching number.

### Small ranks and the remaining range

* [Babanskyy (September 2026)](https://github.com/aconsciousfractal/Four-Uniform-Erdos-Matching-Conjecture#readme) reports the rank-four bound for $n\ge4s+4$. [Hughes (README of 9 December 2026, items 1–4)](https://github.com/mathdiscoveries/erdos-matching-conjecture-s2/blob/35efe56219a3f2ecb84e78147b422f4ebf873149/README.md) reports the bound through rank five and two-star uniqueness for unshifted families above $3k$ at ranks 2, 3 and 5. See also [rank five with $s=2$](https://github.com/quantdev343/erdos-matching-conjecture-k5-s2).
* [Bence-Muk, arXiv:2612.17085v1 (10 December 2026), Theorem 1.1, p. 2](https://arxiv.org/pdf/2612.17085v1#page=2) proves the bound for ranks 2 through 6 above $3k$. [Remark 6.1, p. 7](https://arxiv.org/pdf/2612.17085v1#page=7) reports exact certificates at $(7,21)$ and $(7,22)$ extending the bound to rank seven by recursion, outside that formalization.
* A [public README (15 December 2026)](https://github.com/FlareZ123/sniper/blob/61739a88ec9074aff688fbb8552f4ae6c159d70b/problems/bence-muk-matching-lp-q62/README.md) reports an exact rank-eight candidate giving 591,261 at $n=25$ and the bound at all $n$ by recursion. Its companion also claims strict stability and classification of all rank-eight maximizers, including unshifted families.

Counting the rank-eight claim, the statements located by 16 December 2026 leave at most the following **finite range** for the size bound.

$$
9\le k<\min(r_0,k_0(3)),\qquad 3k+1\le n<\min(5k-2,3k+10\sqrt k,n_0).
$$

Without that claim the range also includes rank eight subject to the same upper limits. The search found no unrestricted size result at $(9,28)$ or explicit unrestricted equality classification at $(4,13),(6,19),(7,22)$. Above the critical layer the known size bounds at small ranks suffice to recover uniqueness by shifting and applying induction to the link. The unspecified thresholds and limits of the search preclude identifying individual pairs as open. The comparison uses public statements and READMEs. We have not independently verified the external certificates and make no priority claim.

## Mathematical and code sources

The reduction to the critical layer follows Bence-Muk §11. The complementary square, the marked points and moment comparisons adapt Iarovikova et al., Appendix E, especially (124)–(125), Lemma 77 and §E.3.3. The proof works directly with a spare point on the uniform layer, controls signed linear coefficients by complementary pairs and checks the remaining rational inequalities at every rank. It uses the Erdős–Ko–Rado intersecting-family bound on a complement. Neither asymptotic theorem is a premise.

Three files reuse [D.-A. Bence-Muk’s MIT-licensed code](https://github.com/bence-muk/emc-three-disjoint/tree/bb5bce14e0ce6e09da767f16950c9037cb50c616) through [LeanPool’s Apache-2.0 distribution](https://github.com/LeanPool/lean-pool/tree/8b871a76c49bde4f9d018bd76aaccc8e61b9f42b/LeanPool/ErdosMatchingThree/Uniform). Both licenses allow modification and redistribution.

| File in EMC/Upstream | Material retained |
|---|---|
| Families.lean | Families.lean with a documentation edit. Shifts, preservation, induction, two-star size and admissibility, connectivity and inversion of a shift. |
| Reduction.lean | Extract from Corollary.lean. Binomial comparisons, rank one, deletion and link, and conditional reduction. The split also records membership in each part. |
| Bookkeeping.lean | Extract from NearStar.lean. Outside and missing sets, membership lemmas and the two-point count. |

Bence-Muk’s formal reduction `emc2_of_diagonal` assumes the size bound at $n=3k+1$ for every positive rank. Here `emc2_critical` proves that hypothesis. The proof of both conclusions uses a strengthened induction that also tracks equality.

Redistribution requires a copy of the [Apache license](EMC/Upstream/LICENSE), the relevant [attribution notice](EMC/Upstream/NOTICE), retention of applicable copyright and MIT permission notices, and prominent notices of changes in modified files. The separately fetched library dependency is licensed under Apache-2.0.

## Checking the two statements

[Challenge.lean](Challenge.lean) contains the two statement placeholders. [Solution.lean](Solution.lean) proves both against the pinned dependencies. The two theorem names and permitted axioms are listed in [comparator.json](comparator.json). Only `propext`, `Classical.choice` and `Quot.sound` are permitted.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

AI review covered the formal proof and related literature.

No human mathematical review is claimed.

[Repository root](../)
