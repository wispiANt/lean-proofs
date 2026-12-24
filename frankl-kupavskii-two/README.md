# Frankl–Kupavskii Conjecture 2 for matching number two

A family of $k$-sets has two disjoint members, has no three pairwise disjoint members, and cannot be covered by two points. How large can it be? We prove the proposed bound, evaluate the maximum and prove attainment throughout the feasible range.

## The question

P. Frankl and A. Kupavskii, [*Two problems on matchings in set families – in the footsteps of Erdős and Kleitman*, arXiv:1607.06126v3, 15 October 2018, p. 4](https://arxiv.org/pdf/1607.06126v3#page=4), state

> **Conjecture 2.** Suppose that $\mathcal F\subset\binom{[n]}{k}$ satisfies $\nu(\mathcal F)=s,\tau(\mathcal F)>s$. Then
>
> $$
> |\mathcal F|\le\max\Big\{\big\{|\mathcal A_i^{(k)}(n,s)|:i=2,\ldots,k\big\},\ |\mathcal H^{(k)}(n,s)|\Big\}.\tag{10}
> $$

Here $\nu$ is the maximum size of a pairwise disjoint subfamily and $\tau$ the minimum number of points meeting every member. At $s=2$, (6) takes the sets using at least $i$ of the first $3i-1$ points. We intersect each prefix with the ground set. For (9), take all sets through point 1, all sets through point 2 meeting a fixed $k$-set $B$ outside the two points, and $B$ itself.

## Exact result

The ground set in the statements is numbered from zero. The first declaration, `frankl_kupavskii_two`, gives (10) for every $n,k$. The hypotheses force $k\ge2$ and $n\ge2k$. On precisely this domain, `frankl_kupavskii_two_sharp` says that the following value is the **greatest element** of the set of possible cardinalities. This includes existence of a family of that size.

Let $d(2)=8$, $d(3)=12$, $d(4)=15$, $d(5)=17$ and $d(k)=3k+1$ thereafter.

| Range | Maximum | An attaining family |
|---|---|---|
| $2k\le n<3k$ | $\binom nk$ | Full layer |
| $n=3k$ | $\binom{3k-1}k$ | All sets avoiding one point |
| $3k<n<d(k)$ | $\binom nk-\binom{n-5}k-5\binom{n-5}{k-1}$ | $\mathcal A_2$ |
| $n\ge d(k)$ | $\binom nk-\binom{n-2}k+1-\binom{n-k-2}{k-1}$ | $\mathcal H$ |

At $(k,n)=(2,8),(3,12)$ the last two formulas coincide. There is no claim of uniqueness. See [the proof](informal-proof.md) for the reduction to shifted families, the treatment of $n=3k+1$ and the exact finite checks.

## Prior work through 16 December 2026

**The covering restriction.** [Frankl–Kupavskii, p. 4, Theorem 3](https://arxiv.org/pdf/1607.06126v3#page=4) give the sharp $\mathcal H$ bound for $k\ge3$, $n\ge27k$ here. The asymptotic alternative concerns growing $s$. They credit Bollobás–Daykin–Erdős for $n>4k^3$ here. [Guo–Lu–Mao, Theorem 1.3](https://arxiv.org/abs/2103.15127) prove the rank-three bound with $\nu\le s$, $\tau>s$ and $n\ge\max(n_0,3s+2)$. At $s=2$ their alternatives are $|\mathcal H|$ and 56. The statement gives no small numerical $n_0$. [Guo–Lu, Conjecture 1.2 and Theorem 1.3](https://arxiv.org/abs/2404.09720) distinguish this result from their own near-partition theorem for large $s$, where nontrivial means no isolated vertex. [Frankl–Wang, Theorem 1.6](https://arxiv.org/abs/2503.08406) give 56 for triples when deleting any pair **preserves** matching number two. Here deleting a pair need only leave a member.

If deleting a single point lowers the matching number, the remaining family is intersecting and has no one-point cover. For $n\ge3k+1$, [Hilton–Milner](https://arxiv.org/pdf/1607.06126v3#page=4) on $n-1$ points plus at most $\binom{n-1}{k-1}$ sets through the point already gives $|\mathcal H|$. In this range it therefore suffices to consider families for which every single deletion preserves matching number two.

Frankl’s [Theorem 5.1](https://users.renyi.hu/~pfrankl/j103.pdf#page=5) and [Theorems 4.1–4.2](https://users.renyi.hu/~pfrankl/2016-5.pdf#page=14) address single-deletion resilience for sufficiently large $n$. [Guo–Lu’s 2022 triple result](https://doi.org/10.1007/s00373-022-02483-1) assumes large $n$ and bounds minimum degree. [Lu–Wang–Yu](https://arxiv.org/pdf/2302.06146#page=3) require large $t$ in Theorem 1.2, while Theorem 1.3 with $t=2$ gives the covering bound for three identical families at $n\ge4k^3$.

For $n<3k$ the full layer works. At $3k$ the classical partition bound of Kleitman (1968) is attained with the covering restriction. Frankl (1987) established uniqueness for the ordinary problem. See [Frankl, pp. 2–3](https://users.renyi.hu/~pfrankl/2016-4.pdf#page=2). Section 1 of the companion text gives an elementary proof for graphs. See also [Shi–Ma on graphs with prescribed matching and covering numbers](https://doi.org/10.1016/j.dam.2025.12.064). We verified bibliographic data only for that article and make no novelty claim for graphs.

For $k\ge2$ and $n=3k+1$, Tyler B. Hughes’s independent [Theorem 8](https://github.com/mathdiscoveries/erdos-matching-conjecture-s2/blob/35efe56219a3f2ecb84e78147b422f4ebf873149/Challenge.lean#L208-L216) gives $|\mathcal F|\le |\mathcal H|+u-1$ when $u>0$ members avoid a fixed pair. This gives the $\mathcal H$ bound for $u=1$. It also gives the winning $\mathcal A_2$ bound whenever some pair has $u\le6,15,16$ at ranks $3,4,5$, respectively. The differences between the two candidate sizes are $5,14,15$ in these cases. The theorem here places no upper bound on $u$.

Sven Benson gives exact minimum counts of missing two-star members for [prescribed exceptions obtained by deleting one point from a common $(k+1)$-set at $n\ge3k$](https://github.com/Svyable/500/pull/102) and [two prescribed intersecting exceptions at $n=3k$](https://github.com/Svyable/500/pull/116). Those counts alone do not bound the total number of outside members.

**Ordinary matching bounds.** The distinction matters even with uniqueness. Above $3k$, excluding the unique full two-star of size $S=\binom nk-\binom{n-2}k$ yields at most $S-1$ from uniqueness alone. Our last row requires a loss of $\binom{n-k-2}{k-1}-1$.

* [Erdős (1965), pp. 93–95, (1), (9)](https://users.renyi.hu/~p_erdos/1965-01.pdf) records the Erdős–Gallai graph case, proves the large-ground-set result for fixed parameters and poses the forcing threshold, one above the ordinary maximum. [Frankl, Theorem 1.1](https://arxiv.org/abs/1205.6847) settles the ordinary triple case. [Frankl (2013), Theorem 1.1](https://users.renyi.hu/~pfrankl/j103.pdf#page=2) gives the two-star and uniqueness for $n\ge5k-2$. His [near-partition result](https://users.renyi.hu/~pfrankl/2016-4.pdf) for large matching number adds no interval here.
* [Frankl–Kupavskii, Theorem 1](https://arxiv.org/abs/1806.08855) require sufficiently large $s$ for $n\ge(5k-2)s/3$. Their [matchings of sizes three and four, Theorem 1](https://arxiv.org/abs/1701.04107) gives another proof of Quinn’s nonuniform result for forbidden size three on $3m+1$ points, complementing Kleitman’s other two residues. The main results of [Frankl–Kupavskii](https://arxiv.org/abs/1607.06122v2) and [Frankl–Wang](https://doi.org/10.2140/moscow.2023.12.197) concern the Boolean lattice. The earlier Frankl–Kupavskii paper also states the uniform conjecture for $n\ge(s+1)k$ as Conjecture 3, (21), and gives a quantitative partial result for the same covering restriction. At $s=2$, [Theorem 5, (22)](https://arxiv.org/pdf/1607.06122v2#page=9) gives $|\mathcal F|\le S-\frac{u-3}{u}\binom{n-k-2}{k-1}$ for $n=(u+1)(k-1)+k+2$, $u\ge3$. [Frankl–Kupavskii’s union problem](https://arxiv.org/abs/1901.09278) constrains union sizes.
* [Bence-Muk, Theorem 1.1 and Remark 6.1](https://arxiv.org/abs/2612.17085) proves the ordinary bound in ranks 2–6 above $3k$ and reports certificates extending it to 7. [Theorems 1.1–1.2 of the subsequent paper](https://arxiv.org/abs/2612.18564) give the ordinary bound and uniqueness for $n\ge3k+10\sqrt k$ and throughout $n\ge3k+1$ for sufficiently large $k$. The ordinary rank 4–6 result was deposited on [27 November 2026](https://doi.org/10.5281/zenodo.24608317). The bounds for large ranks and large ground sets appeared on [9 December](https://doi.org/10.5281/zenodo.25019517), with uniqueness stated by [10 December](https://doi.org/10.5281/zenodo.25025071) and [companion software dated 11 December](https://doi.org/10.5281/zenodo.25107757). [Iarovikova et al., Theorems 1 and 70](https://arxiv.org/abs/2612.23446) give the ordinary maximum and classify extremizers for forbidden size three when $n$ is sufficiently large or when $k$ is sufficiently large and $n\ge3k$. [Wen–Lv, Theorem 1.1](https://arxiv.org/abs/2612.23585) assume sufficiently large matching number.

**Scope of the advance.** At $k\ge3$, the interval $3k+1\le n<27k$ measures the extension beyond Frankl–Kupavskii’s Theorem 3. Independent results already imply the sharp bound in part of this interval. [Javi Lopez, Theorems 4 and 16, pp. 3 and 25](https://github.com/Javilop/erdos-1020-six-sets/blob/cecc1105fd6f865d55176f30244e2793e35e76ed/paper.pdf) (15 December 2026) gives the three-centre $\mathcal H$ maximum for $\nu\le3$, $\tau>3$ from the thresholds $N$ below. Lopez also records [Henry Chan Jung’s earlier rank-five result](https://doi.org/10.5281/zenodo.25082789).

Adjoin a fresh point and all $\binom n{k-1}$ sets through it. A matching uses at most one new set. A three-point cover must include the fresh point, since otherwise a new set can avoid all three points. The remaining two points cannot cover the original family. Thus Lopez’s bound applies on $N=n+1$ points. Subtracting the full star gives
$$
\binom{n+1}k-\binom{n-2}k+1-\binom{n-k-2}{k-1}-\binom n{k-1}=|\mathcal H|.
$$

| $k$ | Lopez’s threshold $N$ | Threshold $n=N-1$ | Remaining $n$ in the interval |
|---|---|---|---|
| 3 | 16 | 15 | 10–14 |
| 4 | 20 | 19 | 13–18 |
| 5 | 23 | 22 | 16–21 |
| 6 | 26 | 25 | 19–24 |
| 7 | 31 | 30 | 22–29 |

The contribution beyond these comparisons is the sharp bound without additional structural hypotheses for the values in the last column and for $3k+1\le n<27k$ for $k\ge8$. The construction $\mathcal A_2$ strictly beats $\mathcal H$ at $(k,n)=(3,10),(3,11),(4,13),(4,14),(5,16)$ and ties it at $(3,12)$ with 80 members. Elsewhere in the interval $\mathcal H$ is larger. We found no previous result covering the full problem. Citation coverage was incomplete, so we make no priority claim for individual pairs.

## Reused code and licenses

This project is distributed under [Apache-2.0](LICENSE). The local `EMC` tree contains the imported modules of [`erdos-matching-three`](https://github.com/wispiANt/lean-proofs/tree/028de0c3269198abdcb8d6b70db9da5092fbee82/erdos-matching-three), Apache-2.0. It is a dependency of this proof. Its partition, shifting, incidence, spectral, swap, marked-point and moment arguments are reused. The mixed averages and square estimates are adapted to a different density. The critical-layer reduction builds on Bence-Muk and the square and moment argument on Iarovikova et al., Appendix E.

Three modules in `EMC/Upstream` include [D.-A. Bence-Muk's MIT code](https://github.com/bence-muk/emc-three-disjoint/tree/bb5bce14e0ce6e09da767f16950c9037cb50c616) via [LeanPool’s Apache-2.0 distribution](https://github.com/LeanPool/lean-pool/tree/8b871a76c49bde4f9d018bd76aaccc8e61b9f42b/LeanPool/ErdosMatchingThree/Uniform). `Families` supplies shifts and cardinalities, `Reduction` the deletion and link split, and `Bookkeeping` the two-point count. Their headers, [license](EMC/Upstream/LICENSE) and [notice](EMC/Upstream/NOTICE) are retained. The mathematical library [at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/065356127b1dc0016f66b7283ce0ce2c4055aa55) is Apache-2.0. No other project checkout or certificate generator is needed.

## Checking the result

The two statement placeholders are in `Challenge.lean`. The completed declarations are in `Solution.lean`. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

AI review covered the formal proof and related literature.

No human mathematical review is claimed.

[Repository root](../)
