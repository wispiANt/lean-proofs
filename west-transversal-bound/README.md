# The West transversal bound for uniform hypergraphs of maximum degree three

**Every finite $k$-uniform hypergraph of maximum degree at most three satisfies
$\tau\le n/k+m/6$ for every integer $k\ge2$.** Here $n$ counts vertices and
$m$ counts edge occurrences. A transversal meets every edge, and $\tau$ is its
minimum possible size.

## Question and scope

Michael A. Henning and Anders Yeo, [*Transversals in regular uniform hypergraphs*](https://doi.org/10.1002/jgt.23051),
*Journal of Graph Theory* **105** (3), 468–485, March 2024, published online
5 November 2023, [accepted manuscript p. 7](https://findresearcher.sdu.dk/ws/files/263877160/jgt.23051.pdf#page=8)
(PDF page 8 including the cover sheet), state

> **Conjecture 12 ([10])** For all $k \ge 2$ if $H \in \mathcal{H}_{3,k,n,m}$, then $H$ satisfies the West bound, that is, $\tau(H) \le \frac{n}{k} + \frac{m}{6}$.

Their edges form a finite multiset (accepted manuscript, p. 1). The class $\mathcal H_{3,k,n,m}$ allows degrees from zero to three (p. 2). In `West.conjecture12` an edge is given
by an index `i : I` and its vertex set `edge i`. Distinct indices with equal
sets count separately toward $m$ and each incident degree. The vertex set may
include isolates. The displayed infimum in [Challenge.lean](Challenge.lean)
ranges over the sizes of all transversals. The whole vertex set qualifies by
uniformity, and `West.exists_transversal` proves attainment even for an empty
index type. [Solution.lean](Solution.lean) has exactly one comparison target.

The [informal proof](informal-proof.md) explains the stronger result in
[West/Main.lean](West/Main.lean). For an exact fractional edge cover $f$ of
a rank-at-most-three system on $q$ points, let $p,s$ be the total weights on
pairs and singletons, respectively. With $\rho$ the minimum edge cover size,
`West.weighted_cover` proves $2\rho\le q+2p/3+s$. The supporting
`West.additive_cover` gives $\rho\le |f|+q/6$. Duality gives
`West.transversal_bound` and hence the stated conjecture.

## Origin and prior results

Douglas West discussed [covering numbers at REGS 2009](https://dwest.web.illinois.edu/regs/hyptrans.html).
Henning and Yeo cite his questions as motivation and attribute the degree restriction
to their [2013 paper](https://doi.org/10.1016/j.disc.2013.01.012), reference [10] in the accepted manuscript.
Their [2015 preprint, p. 6](https://arxiv.org/pdf/1504.02650v1#page=6)
([published in 2016](https://doi.org/10.37236/5304)) distinguishes Question 1,
about minimum edge size, from the following restatement.

> **Conjecture 1 ([9])** For all $k ≥ 2$, if $H$ is a $k$-uniform hypergraph on $n$ vertices with $m$ edges satisfying $∆(H) ≤ 3$, then $τ(H) ≤ n/k + m/6$.

Removing the degree condition fails in general. No linearity is assumed.

| Range | Earlier result |
| --- | --- |
| $k=2,3$ | Both hold without a degree cap. The 2015 preprint (pp. 6–7) attributes the $k=2$ bound and both equality characterizations to Henning and Yeo’s 2013 paper ([9] in the preprint, [10] in the accepted manuscript), and the $k=3$ bound to Chvátal and McDiarmid. Theorem 7 of the accepted manuscript (p. 5) also credits Tuza for $4τ≤n+m$, sufficient when $m≤n$. |
| All $k$, maximum degree at most two | Henning and Yeo’s 2013 paper, cited as [9] on p. 7 of the 2015 preprint. |
| $k=4$ | Henning and Yeo, 2015 preprint, Theorem 2, p. 4, published in 2016 and cited as [11] in the accepted manuscript. |
| $k=6$ | Henning, Christian Löwenstein and Yeo, [*The Tuza–Vestergaard Theorem*](https://doi.org/10.1137/22M1475508), SIAM J. Discrete Math. **37** (2023), 1275–1310, reference [8]. The original question and [the 2023 abstract](https://doi.org/10.1137/22M1475508) concern three-regular systems. For the full maximum-degree result we rely on Henning and Yeo’s explicit statement immediately after Conjecture 12 (accepted manuscript, p. 7). |
| Three-regular | In the accepted manuscript (pp. 4–7), Henning and Yeo report that Tuza determined $θ_{r,2}=r/(r+1)$ and $θ_{2,k}$ for all $k$. Henning and Yeo record $θ_{3,k}=3/(2k)$ for $k=2,3,4,6$ and the matching lower bound whenever $2∣k$ or $3∣k$. Conjecture 13 asks for the upper bound for every $k$. The 2026 result below implies that upper bound. |

Eli Berger and Ron Holzman, [*A sharp bound on the integrality gap in the
3-set cover problem*](https://arxiv.org/abs/2606.16921v1), 15 June 2026,
Theorem 1.2 (p. 3), prove the sharp $ρ≤3ρ^*/2$ for rank three, where $ρ^*$ is the fractional optimum. Theorem 1.1 (p. 2) suffices for ranks one and two. Corollaries 1.3–1.4 (p. 3) give $ρ≤q/2$ for triple systems admitting an exact fractional cover and hence for regular triple systems. This settles the three-uniform case of the regular covering problem of de A. Moreira and Kohayakawa (p. 4).

In the dual of a three-regular system, each vertex supplies a triple of edge
indices with weight $1/k$. Summing coincident weights gives an exact fractional
cover, so Conjecture 13 follows for every $k$. Even in a mixed system, if the
triples alone admit such a cover, then $τ≤m/2≤n/k+m/6$ since $km≤3n$.

In general, after removing empty sets, $3|f|/2$ exceeds $|f|+q/6$ by
$(p+2s)/6$. This compares estimates for the given cover, since $ρ^*$ may be
smaller than $|f|$. Berger and Holzman’s Proposition 3.1 (p. 9) gives
$ρ≤(q-1)/2$ for rank three with a factor-critical shadow and $p+s<1$.
We extend the threshold to $2p/3+s<1$ using their Lemma 3.10 (p. 18).

Relative to results located through 16 December 2026, this proof settles
**$k=5$ and every $k≥7$ for general maximum degree at most three**.
It covers arbitrary mixtures of degrees and allows repeated edges.
Citation coverage is incomplete.

For every $k$, the Chvátal–McDiarmid bound $(n+⌊k/2⌋m)/⌊3k/2⌋$ (see West’s REGS page) implies the West bound when $km≤2n$, even if some degrees are three. For odd $k$ it suffices that $(3k-5)km≤6(k-1)n$, giving $m≤12n/25$ at $k=5$. Repeated edges can be discarded before applying the bound.

Other independent results checked for overlap include Henning and Yeo's
[extensions for six-uniform systems](https://doi.org/10.1016/j.ejc.2025.104201)
(including $2n/7$ for four-regular systems, Corollary 13 as reported by Shan on p. 4),
[Ali Uyar's five- and six-uniform bounds](https://doi.org/10.5281/zenodo.24852166),
Erfang Shan's results on [intersecting systems](https://arxiv.org/abs/2612.20621v1)
and John M. Campbell's solution of [a connected four-uniform problem](https://arxiv.org/abs/2612.09852v1) (Theorem 3, p. 23).

For $k=5$, [Eustis, Henning and Yeo](https://doi.org/10.1016/j.disc.2015.10.034) give a degree-dependent estimate with one exception for connected systems of maximum degree at most four (Shan, p. 13, (4.5)). Its degree-three coefficient $4/13$ exceeds $3/10$. Uyar’s bound (abstract, item 2, also reported by Shan on p. 4) $92625τ≤23373n+11542m$ for minimum edge size five also allows more than $3n/10$ at $m=3n/5$.

Shan (pp. 1, 31) proves $44τ≤9n+7m$ for intersecting systems of minimum edge size five and for connected five-uniform systems with matching number two and $Δ≤3$. For intersecting seven-uniform systems he proves in Theorem 5.4 (p. 18) $20τ≤3(n+m)$. For uniformities five and seven respectively, these two estimates agree with the West bound at $km=3n$ and are weaker at $km<3n$. For linear intersecting systems he also proves in Theorems 6.4 and 6.10 (pp. 24, 26) $(k+1)τ≤n+m$ for $k=5,6,7$, which implies the West bound in these special cases for $Δ≤3$.

At $k=5$, Shan’s $44τ≤9n+7m$ estimate exceeds the West expression by $(3n-5m)/660$. Shan (Corollary 4.7 and Remark 4.8, pp. 12–13) also gives sharp three-regular intersecting examples with $n=10$ and $τ=3$, which together with Berger and Holzman’s bound give $θ_{3,5}=3/10$.

For five-uniform systems of maximum degree at most three, the [Eustis–Henning–Yeo](https://doi.org/10.1016/j.disc.2015.10.034) degree bound as adjusted by Shan for repeated edges (p. 13) gives $τ≤n_1/5+9n_2/35+4n_3/13$, where $n_i$ counts degree-$i$ vertices. This (see West’s REGS page) implies the West bound whenever $n_1/30+n_2/105≥n_3/130$. These independent comparisons play no role in the proof.

## Verification scope

The single comparison target is `West.conjecture12`. The supporting results are `West.transversal_bound`, `West.exists_transversal`, `West.weighted_cover` and `West.additive_cover`.
Use the pinned version and dependency manifest to inspect the axioms of these results.

The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
The sole `sorry` is the required statement placeholder in `Challenge.lean`.
The solution does not import it.

## Attribution and changes

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

AI review covered the formal proof and related literature.

No human mathematical review is claimed.

Code is distributed under [Apache 2.0](LICENSE). The mathematical adaptation
credits Eli Berger and Ron Holzman, copyright 2026, paper linked above,
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The translation
and the extension to weighted penalties, the partial-shadow analysis and the
final substitution are modifications. No endorsement or warranty is implied.
The proof uses substantial formal work from the following repositories.
The included modules retain their attribution notices. [NOTICE](NOTICE) summarizes the sources and adaptations for this distribution.

* [Google DeepMind, formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026/tree/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2606.16921),
  `704d409a167f1834d9c4b31e8c03bba27373ed83`, Apache 2.0. The `Papers` modules supply
  cover definitions, matching and factor-critical arguments and ordered coverability.
* [Google DeepMind, formal-papers](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib),
  `73c76b4ba5589d4214cc55baeacc7d3984d29c86`, Apache 2.0. `PaperLib` supplies
  hypergraph definitions, factor-criticality and Gallai–Edmonds.
* [TauCetiProject, TauCeti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti),
  `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, Apache 2.0. The transitive
  dependencies supply hypergraph and Hall deficiency results.

The table compares each vendored module with its pinned source. Unused
modules are omitted. The table also identifies adaptations in `West` from
Google DeepMind’s formal-papers-2026. `Challenge.lean` expands the problem and `Solution.lean`
applies the proved bound to that same statement.

| File | Change or origin |
| --- | --- |
| `Papers/arxiv_2606_16921/BipartiteMatching.lean` | Unchanged. |
| `Papers/arxiv_2606_16921/Coverability.lean` | Renamed the strong induction case for the pinned release. |
| `Papers/arxiv_2606_16921/CoverabilityGallai.lean` | Unchanged. |
| `Papers/arxiv_2606_16921/CoverabilityOrder.lean` | Unchanged. |
| `Papers/arxiv_2606_16921/CoverabilityOut.lean` | Unchanged. |
| `Papers/arxiv_2606_16921/CoverabilityShortening.lean` | Unchanged. |
| `Papers/arxiv_2606_16921/Defs.lean` | Unchanged. |
| `Papers/arxiv_2606_16921/FactorCriticalPartition.lean` | Renamed the strong induction case and expressed the two-point path by a conditional. |
| `Papers/arxiv_2606_16921/GraphPrelims.lean` | Unchanged. |
| `Papers/arxiv_2606_16921/MinimalCounterexample.lean` | Unchanged. |
| `Papers/arxiv_2606_16921/OddCycleShortening.lean` | Renamed the strong induction case for the pinned release. |
| `Papers/arxiv_2606_16921/RankThreeReduction.lean` | Unchanged. |
| `PaperLib/Combinatorics/Hypergraph/Defs.lean` | Unchanged. |
| `PaperLib/Combinatorics/SimpleGraph/FactorCritical.lean` | Retained the definition, characterizations and isomorphism transport. Removed the unrelated imports, keeping the matching import. |
| `PaperLib/Combinatorics/SimpleGraph/GallaiEdmonds.lean` | Renamed the strong induction case for the pinned release. |
| `TauCeti/Combinatorics/Hall/Deficiency.lean` | Unchanged. |
| `TauCeti/Combinatorics/Hypergraph/Basic.lean` | Unchanged. |
| `West/Accounting.lean` | Weighted proof. |
| `West/Block.lean` | Weighted proof. |
| `West/Classes.lean` | Weighted proof. |
| `West/ClassesCount.lean` | Weighted proof. |
| `West/Construct.lean` | Weighted proof. |
| `West/Deficiency.lean` | Adapted from RankThreeReduction, deficiency with weighted trace costs. |
| `West/Dual.lean` | Weighted proof. |
| `West/Expose.lean` | Adapted from GraphPrelims, restriction for an exposed component. |
| `West/Induction.lean` | Weighted proof. |
| `West/Last.lean` | Weighted proof. |
| `West/Main.lean` | Weighted proof. |
| `West/Minimal.lean` | Adapted from MinimalCounterexample, weighted minimality. |
| `West/Ordered.lean` | Adapted from MainTheorem, order construction for the ordered lemma. |
| `West/Partial.lean` | Weighted proof. |
| `West/PartialBase.lean` | Adapted from MinimalCounterexample, partial shadow and expensive components. |
| `West/PartialCover.lean` | Adapted from MinimalCounterexample, recombination of covers. |
| `West/PartialOutside.lean` | Weighted proof. |
| `West/PartialPack.lean` | Weighted proof. |
| `West/PartialSep.lean` | Weighted proof. |
| `West/PreConfig.lean` | Weighted proof. |
| `West/Reduction.lean` | Adapted from RankThreeReduction, passage from the local to the weighted bound. |
| `West/Refined.lean` | Weighted proof. |
| `West/Repair.lean` | Weighted proof. |
| `West/RepairGE.lean` | Weighted proof. |
| `West/RepairSeq.lean` | Weighted proof. |
| `West/Residual.lean` | Weighted proof. |
| `West/Sequence.lean` | Adapted from MinimalCounterexample, admissibility as successive graph steps. |
| `West/Stall.lean` | Weighted proof. |
| `West/StallBounds.lean` | Weighted proof. |
| `West/StallEdge.lean` | Weighted proof. |
| `West/StallGE.lean` | Adapted from MinimalCounterexample, restriction of a matching across a closed cut. |
| `West/StallSum.lean` | Weighted proof. |
| `West/Synthetic.lean` | Weighted proof. |
| `West/SyntheticConfig.lean` | Weighted proof. |
| `West/SyntheticMass.lean` | Weighted proof. |
| `West/Trace.lean` | Weighted proof. |
| `West/Weight.lean` | Weighted proof. |

[Repository root](../)
