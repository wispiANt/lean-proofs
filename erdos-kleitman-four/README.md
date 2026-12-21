# The Erdős–Kleitman problem for four disjoint members on 4k+1 points

Let $e(n,s)$ be the largest cardinality of a family of subsets of an $n$-element set with no $s$ pairwise disjoint members. Members may have different sizes.

## The question

[Chi and Wang, *Extremal Families for the Erdős–Kleitman Problem: The Missing Constructions*, 31 August 2026, p. 4](https://arxiv.org/pdf/2607.25611v2#page=4)

> **Conjecture 1.4.** For every $n$ and $s$ with $n=sm+c=s(m+1)-\ell$, we have
>
> $$e(n,s)=\max\{ |\mathcal H^0(m,s,\ell)|, |\mathcal H^1(m,s,\ell)|,\ldots,|\mathcal H^m(m,s,\ell)|,|\mathcal P(m,s,\ell)|\}.$$
>
> Moreover, every extremal family is isomorphic to one of the candidates attaining this maximum.

[Chi, Kupavskii, Sokolov and Wang, *Solution of the Erdős–Kleitman matching problem for large matchings*, 6 December 2026, pp. 2–3](https://arxiv.org/pdf/2612.09792v1#page=2) give the definitions in (1.1)–(1.2) and state the numerical question on p. 3.

> **Conjecture 1.2 (Chi–Wang [3]).** For all integers $m\ge 1$, $s\ge 2$ and $0\le c<s$, with $\ell=s-c$, we have
>
> $$e(ms+c,s)=\max\Big\{\max_{0\le k\le m}|\mathcal H^k(m,s,\ell)|, |\mathcal P(m,s,\ell)|\Big\}.$$

Frankl and Kupavskii introduced $\mathcal P$ [in Definition 3](https://arxiv.org/pdf/1607.06122v2#page=2). In the notation above $\mathcal H^i$ takes sets $S$ with $i|S|+|S\cap A|\ge m(i+1)$ for $|A|=ms-ic-1$. The family $\mathcal P$ takes sets with $|S|+|S\cap M|\ge m+1$ for $|M|=\ell-1$.

## Result

We settle the case $s=4$, $m=k\ge1$, $c=1$, $\ell=3$ of both questions. The general conjectures extend beyond this case. With $n=4k+1$,

$$e(n,4)=\sum_{j=k+1}^n\binom nj+\binom nk-\binom{n-2}k+\binom{n-2}{k-3},$$

where the last term is zero for $k<3$. Four forbidden members must be distinct. The maximum and the classification hold both with and without permission to include the empty set. No maximizer contains it.

* For $k\ge2$ every maximizer is $\mathcal P$ for a pair of marks $M$. Take every set of size at least $k+1$, the $k$-sets meeting $M$, and the $(k-1)$-sets containing $M$.
* On five points the maximum is 28. One may take all sets of size at least two and two singletons. Alternatively take all sets of size at least two except a pair and add the three singletons outside that pair. The latter is $\mathcal H^0$. The singleton counts distinguish the two orbits.

All candidates satisfy the matching restriction by summing the defining weights. Thus exhibiting the winning candidates and classifying all maximizers gives the stated specialization even without separate comparisons of candidate sizes.

## Prior results and parallel work

As of 16 December 2026 the following ranges were visible in public statements.

* [Frankl and Kupavskii, 3 August 2018, pp. 1–2](https://arxiv.org/pdf/1701.04107v2#page=1) record Kleitman's results at $n=4m-1$ and $4m$ and prove the $4m+2$ case in Theorem 1. For $m\ge1$, put $U=\sum_{j=m+1}^n\binom nj$. The three values in that order are $U+\binom nm$, $U+\tfrac34\binom nm$ and $U+\binom{n-1}{m-1}$. Together with the present result these cover the numbers for all $n\ge4$.
* [Kupavskii and Sokolov, 26 November 2025, pp. 3–5](https://arxiv.org/pdf/2511.21628v1#page=3) recall the $m=1$ result of Frankl and Kupavskii in Theorem 2 and solve $n\le3s$ in Theorem 3 together with earlier results. This gives 28 and 481 here. For $n=9$ their four candidates have sizes 481, 476, 480 and 480. Their classification in Theorem 3 is for shifted families.
* On 13 December 2026 [14](https://github.com/Svyable/500/pull/14) and [18](https://github.com/Svyable/500/pull/18) reported $e(13,4)=7936$. [34](https://github.com/Svyable/500/pull/34) and [35](https://github.com/Svyable/500/pull/35) report discharging the compression assumption in 18. [20](https://github.com/Svyable/500/pull/20) builds on 14 and reports formal verification of the value in a later update. Reports 14, 20 and [52](https://github.com/Svyable/500/pull/52) claim that every maximizer is the two-mark family up to relabelling, using computer assistance and a written inverse-shift argument. [57](https://github.com/Svyable/500/pull/57) also reports sharp costs for a single outside set. On 15 December [173](https://github.com/Svyable/500/pull/173) reported formal verification of $e(17,4)=128888$. We count both values and the full 13-point classification as prior claims.
* On 16 December 2026 [183](https://github.com/Svyable/500/pull/183) reported candidate counts through $m=8$. [184](https://github.com/Svyable/500/pull/184), [185](https://github.com/Svyable/500/pull/185) and [194](https://github.com/Svyable/500/pull/194) reported the general construction, its exact size and a comparison with two baseline counts for $m\ge3$. [197](https://github.com/Svyable/500/pull/197) reports comparisons with every $\mathcal H^i$ for $3\le m\le6$. [199](https://github.com/Svyable/500/pull/199) reports that a shifted admissible family on 21 points contains at most one of five specified sets. [200](https://github.com/Svyable/500/pull/200) reports a computation at 21 points that reduced the gap between a shifted linear programming relaxation and the construction from 13,750 to 4,609. Later that day [204](https://github.com/Svyable/500/pull/204) reported a zero numerical gap. [205](https://github.com/Svyable/500/pull/205) corrected six invalid rows and reported an integer certificate bounding the number of small sets by 63,156 in the shifted problem. [207](https://github.com/Svyable/500/pull/207) and [208](https://github.com/Svyable/500/pull/208) checked selected rows and coefficient blocks in Lean. Report 208 still lists $e(21,4)=2{,}078{,}148$ as a candidate, with the complete certificate replay and compression argument among the remaining steps. We checked the scope of these reports without independently verifying their proofs.
* For sufficiently large $s$, Kupavskii and Sokolov determine the value and shifted maximizers for [fixed $m$ and $c=1$](https://arxiv.org/pdf/2605.00996v1#page=2) and also treat [small $\ell$](https://arxiv.org/pdf/2605.04379v1#page=4). Chi and Wang treat [small $\ell$](https://arxiv.org/pdf/2605.06389v3#page=3), [large $\ell$](https://arxiv.org/pdf/2605.09535v3#page=3) and [intermediate candidates](https://arxiv.org/pdf/2607.25611v2#page=3). [Chi, Kupavskii, Sokolov and Wang](https://arxiv.org/pdf/2612.09792v1#page=3) prove the value and classification for each fixed $m\ge3$ and all $s\ge s_0(m)$, uniformly in $c$. These results do not establish the case $s=4$ for arbitrary $m$.

Among the public statements we located through 16 December 2026, we found a size announcement for $k=4$ but no classification of all maximizers. For $k=5$ we count the 21-point computation as prior evidence for the value. For $k\ge5$ we found no classification of all maximizers. Our proof covers every $k\ge1$ and all labelled families. This assessment makes no priority claim.

## Checking the result

The shared verification scripts are in the [repository root](../).

The [three statements](Challenge.lean) contain placeholders. The [solution](Solution.lean) proves them independently of that file. Ground-set labels start at zero. With this directory at the root of the [submission repository](https://github.com/wispiANt/lean-proofs), run `bash scripts/verify-comparator.sh erdos-kleitman-four` from that root to compare the statements.

See [the proof](informal-proof.md) for the counting arguments and exact certificates. All certificate data are included in the source.

## Provenance

The argument adapts the square and moment method of [Iarovikova et al., Appendix E](https://arxiv.org/abs/2612.23446v1) through the uniform three-member argument. See the preserved headers, [license](EMC/Upstream/LICENSE) and [notice](EMC/Upstream/NOTICE). The [library dependency](https://github.com/leanprover-community/mathlib4/tree/065356127b1dc0016f66b7283ce0ce2c4055aa55) is Apache-2.0.

| Files | Reused declarations and changes | Source and license |
| --- | --- | --- |
| `EMC/*.lean` | Averaging, counting, spectral and polynomial modules, including `avg_disj_comm` in `SwapAvg.lean`. | [Uniform three-member project](https://github.com/wispiANt/lean-proofs/tree/28303139dde487a23077fb413623fc469acd1012/erdos-matching-three), Apache-2.0 |
| `EMC/Upstream/Families.lean`, `EMC/Upstream/Bookkeeping.lean`, `EK/Shift.lean` | The first two files retain `card_shift` and `card_bookkeeping`, respectively. The last adapts shifting to four disjoint members in `exists_shifted_layers`. | [Daniel-Antoniu Bence-Muk](https://github.com/bence-muk/emc-three-disjoint/tree/bb5bce14e0ce6e09da767f16950c9037cb50c616), MIT, via [LeanPool](https://github.com/LeanPool/lean-pool/tree/8b871a76c49bde4f9d018bd76aaccc8e61b9f42b/LeanPool/ErdosMatchingThree/Uniform), Apache-2.0 |

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification. Claude Opus 5.5 double-checked the Lean formalisation against the mathematical statements and documentation.

The initial reviews comprised one formal proof review and two literature reviews. A further review checked the revised package and its citations. The literature reviews covered public statements and project descriptions only. No human review.
