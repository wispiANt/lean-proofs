# lean-proofs

Lean 4 / Mathlib formalizations by wispiANt, submitted to the
[Palomar registry](https://palomar-registry.org/) through its
[submission form](https://submit.palomar-registry.org/).

Each folder is a self-contained Lake project (Challenge, Solution, Comparator config and
`formalization.yaml`), built from the [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate)
layout. A proof is added here only once it is complete and checked.

## Open questions settled

An open question, or a named case of one, answered here. For Yuster’s Conjecture 1, Lean proves the fractional bound; the conjecture follows by a published transfer theorem not formalized here.

| Folder | Result | Palomar ID |
| --- | --- | --- |
| [bollobas-scott-mixed-partition](bollobas-scott-mixed-partition/) | The Bollobás–Scott bipartition bound for hypergraphs with mixed edge sizes (display (19) of Bollobás and Scott 2002; Conjecture 1.4 of Lin and Zeng) fails at rank six, with arbitrarily large counterexamples, and holds for simple hypergraphs with edges of sizes 1 to 4, giving display (14) of Bollobás and Scott for k = 2, r = 4 on simple hypergraphs | Pending submission |
| [bourin-monotone-pair](bourin-monotone-pair/) | For a monotone pair A, B of positive semidefinite matrices and normal Z, ‖AZB‖ ≤ 2‖ZAB‖ in every Ky Fan norm and every symmetric gauge of the singular values, ‖AZB‖₁ ≤ √3‖ZAB‖₁, and 2 is sharp for each fixed Ky Fan index (Cao’s Question 6.4) | Pending submission |
| [bunger-row-norm](bunger-row-norm/) | Bünger’s conjecture: a real n × n matrix whose rows all have Euclidean norm at least √(n−1) has a nonzero x with \|Ax\| ≥ \|x\| entrywise; for n ≥ 3, strict expansion fails only for Rump’s staircase matrix up to signs and a common permutation | Pending submission |
| [crim-conway-pair](crim-conway-pair/) | In CRIM, a partition has Conway pair (1,0) exactly when its boundary word lies in an explicit three-family regular language (Bašić–Gottlieb–Krnc Question 4), with the counts by boundary length and normal value one on all even boundaries | Pending submission |
| [directed-location-domination](directed-location-domination/) | Every finite twin-free digraph on n vertices has a locating-dominating set T with 3|T| ≤ 2n + (number of sources), so |T| ≤ 2n/3 without sources and |T| ≤ ⌈2n/3⌉ in general, while the exact 2n/3 fails with a source (the question in Section 8 of Foucaud, Heydarshahi and Parreau) | Pending submission |
| [edge-disjoint-cycle-cover](edge-disjoint-cycle-cover/) | Conjecture 9.2 of Lo, Patel and Yıldız is false: for every k ≥ 3 and n ≥ 11 there is a digraph on n vertices with minimum semi-degree at least n/k that no family of edge-disjoint cycles covers, and there is a strongly connected such digraph on 12 vertices with minimum semi-degree 4 | Pending submission |
| [erdos-matching-three](erdos-matching-three/) | Erdős’s matching conjecture for three pairwise disjoint sets holds for every rank k ≥ 1 and n ≥ 3k, with the extremal families characterised | Pending submission |
| [fractional-triangle-decomposition](fractional-triangle-decomposition/) | Every n-vertex tournament (n ≥ 3) has a full fractional triangle decomposition of transitive weight at least n(n−3)/6; hence Yuster's Conjecture 1 | [PALOMAR-2026-12-06-000069](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000069&version=1) |
| [fusible-conjecture](fusible-conjecture/) | For a fusible number x with successor y, every fusible number in the n-th window of [x+1, y+1) is the fusion of the n-th successor of x with a fusible partner: every fusible number is meek (Erickson–Nivasch–Xu Conjecture 7.1) | Pending submission |
| [half-diameter-subsets](half-diameter-subsets/) | For every n ≥ 2 there is an n-point planar set of diameter 1 in which every subset of diameter at most 1/2 has at most ⌈(n + 1)/7⌉ points, so Conjecture 21 of Dumitrescu and Lángi, g(n) = n/6 − O(1), is false; the construction is close to Bezdek and Henderschedt's Example 2 | Pending submission |
| [locating-total-domination](locating-total-domination/) | Every finite twin-free graph on n vertices without isolated vertices has a locating-total dominating set of size at most 2n/3 (Foucaud–Henning Conjecture 1) | Pending submission |
| [nonclustered-colourability-threshold](nonclustered-colourability-threshold/) | A nonclustered sequence of 3-uniform hypergraphs satisfying (A4) with r = 2 whose random induced subhypergraph is not 2-colourable with probability tending to 1 at some p = o(p_H): a negative answer to Problem 2.12 of Friedgut, Kuperwasser, Samotij and Schacht for s = 3, r = 2 | Pending submission |
| [odd-regular-cycle-edge](odd-regular-cycle-edge/) | Every finite simple (2k+1)-regular graph on n ≥ 1 vertices has an edge partition into at most n − 1 parts, each a single edge or a 2-regular subgraph (Conjecture 6.4 of Akbari, Aloni, Beikmohammadi and Clow) | Pending submission |
| [perfect-matching-diameter](perfect-matching-diameter/) | In the perfect matching association scheme on K₂ₙ (n ≥ 2), every relation graph is connected and none has larger diameter than the switch graph, whose diameter is n − 1 (Conjecture 30 of Gupta, Herman, Lacaze-Masmonteil, Maleki and Meagher); for n ≥ 5 every other relation has diameter at most n − 2 | Pending submission |
| [rainbow-connection-surplus](rainbow-connection-surplus/) | There is a constant C (C = 512 works) such that every graph on at least two vertices with minimum degree at least n/2 + C has rainbow connection number at most 2 (Conjecture 6.1 of Barát, Boyadzhiyska and Freschi), with Ore-type and minimum-degree forms | Pending submission |
| [rainbow-diamonds](rainbow-diamonds/) | Every finite simple graph of maximum degree at most six has a proper 21-colour edge colouring in which every diamond (K4 minus an edge) is rainbow (Wang’s Conjecture 1.4 at degree six) | [PALOMAR-2026-12-07-000038](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000038&version=1) |
| [rainbow-path-q5](rainbow-path-q5/) | Every properly edge-coloured subgraph of the five-dimensional cube with no rainbow path of five edges has at most 64 edges (Crawford–King–Spiro Conjecture 2, five-edge path in dimension five) | [PALOMAR-2026-12-07-000048](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000048&version=1) |
| [regular-hypergraph-vacancy](regular-hypergraph-vacancy/) | For every fixed k ≥ 3, a uniformly random matching of an n-vertex d-regular linear k-uniform hypergraph leaves (1 + o(1)) n d^(−1/k) vertices uncovered in expectation, for every order n (Question 9.2 of H. Lee, arXiv:2611.17197) | Pending submission |
| [sarvate-zhang-embedding](sarvate-zhang-embedding/) | For m ≥ 3 groups, m ≡ 1, 3 (mod 6), group size n ≡ 5 (mod 6) and index λ ≡ 1, 5 (mod 6), the least number of added points needed to embed every group-divisible triple system into a balanced triple system of the same index, with repeated blocks allowed (the open case of Sarvate and Zhang 2024) | Pending submission |
| [sidorenko-systems-f3](sidorenko-systems-f3/) | Two systems of linear equations over F₃ that are Sidorenko, answering Questions 5.4 and 5.5 of Kamčev, Liebenau and Morrison | Pending submission |
| [square-difference-graph](square-difference-graph/) | The graph on the integers joining numbers that differ by a nonzero square has finite induced subgraphs of arbitrarily large chromatic number and girth (Alweiss’s Conjecture 6.4) | Pending submission |
| [tuza-tournaments](tuza-tournaments/) | In every tournament, the transitive triangles can be covered by at most twice as many arcs as the largest arc-disjoint packing has triangles (Tuza’s Problem 32, tournament case) | [PALOMAR-2026-12-07-000011](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000011&version=1) |
| [yuster-directed-c4](yuster-directed-c4/) | There is a finite loopless digraph in which the fewest arcs meeting every directed 4-cycle exceed twice the most arc-disjoint directed 4-cycles: a counterexample to Yuster’s Conjecture 1.5 at k = 4 | [PALOMAR-2026-12-08-000012](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000012&version=1) |

## Partial progress and related results

New bounds, special cases and extensions. Some also give asymptotic results using theorems not formalized here.

| Folder | Result | Palomar ID |
| --- | --- | --- |
| [brualdi-interchange-diameter](brualdi-interchange-diameter/) | For r × c binary matrices with equal row and column sums, the interchange distance is at most rc/4 minus an agreement term plus o(rc), uniformly in the margins and the aspect ratio, and the agreement correction is sharp to leading order; for every size it is at most (2 − π²/6)rc < 0.3551rc. Brualdi's exact rc/4 conjecture remains open | Pending submission |
| [diameter-three-orientation-threshold](diameter-three-orientation-threshold/) | For n ≥ 10000, the least size forcing an orientation of diameter at most three among bridgeless graphs of order n is C(n−2,2) + 4, with a sharp example for every n ≥ 5 (the exact value at d = 3 for large n; Boriboon–Kittipassorn’s Conjecture 4 fails there) | Pending submission |
| [directed-c4-packing](directed-c4-packing/) | Every Eulerian orientation of K_{r,c} has fractional directed-4-cycle packing number rc/4 and, for r ≤ c, at least (rc/4)(1 − √(2r/c)) arc-disjoint directed 4-cycles; every regular tournament on n vertices has a fractional directed-4-cycle packing of weight at least n(n − 3)/8 | [PALOMAR-2026-12-09-000043](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-09-000043&version=1) |
| [duchi-expected-norm-amgm](duchi-expected-norm-amgm/) | Duchi’s expected operator norm comparison of sampling without and with replacement: for orthogonal projections it holds exactly when m ≤ 3 or (m = 4, n ≤ 7), with a sharp four-draw constant for n ≥ 96; the PSD case m ≤ 3 is Israel–Krahmer–Ward’s theorem | Pending submission |
| [erdos-rothschild-conditional](erdos-rothschild-conditional/) | Conditional on Theorem 5.2 and the perfect-colouring part of Theorem 2.12 of the same paper (published, not formalized here), Pikhurko and Staden’s Conjecture 1.14 on the Erdős–Rothschild problem for (k+1, k) holds for every k ≥ 3; the numerical comparison is proved unconditionally | Pending submission |
| [fractional-tt3-packing](fractional-tt3-packing/) | Every n-vertex tournament has a fractional packing of transitive triples of weight at least ⌈n(n−3)/6⌉; hence n²/6 − o(n²) arc-disjoint transitive triples | [PALOMAR-2026-12-05-000016](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000016&version=3) |
| [fractional-tt4-packing](fractional-tt4-packing/) | Every n-vertex tournament has fractional TT4 packing number at least (3/4)(C(n,2) − t₇(n)); for n ≤ 16 the minimum is C(n,2) − t₇(n). An informal transfer gives at least (3/56)n² − o(n²) arc-disjoint TT4s asymptotically | [PALOMAR-2026-12-14-000053](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000053&version=1) |
| [most-frequent-sumset-sizes](most-frequent-sumset-sizes/) | Questions 1 and 2 of Awan, Miller, Nguyen, Senger and Wong on the most frequent sizes of hA: for k ≥ 4 the h most frequent sizes are the expected list once q > c_k h^(2k−4) (improving the exponent 2k−1 of their Remark 4.2), the proportion of B_h-sets tends to 1 exactly when h = o(q^(1/(k−2))), and for h = 2, k = 4 the Question 2 quantity has a strict peak at every q = 12n+1 (n ≥ 3), so it is not eventually monotone | Pending submission |
| [noncommutative-amgm-four-factors](noncommutative-amgm-four-factors/) | Noncommutative AM–GM inequalities for two, three and four positive semidefinite factors across seven families, including four-factor cases of Recht and Ré’s conjecture | Pending submission |
| [pendant-wheel-bootstrap](pendant-wheel-bootstrap/) | For the six-spoke wheel with a pendant edge at its hub, the graph bootstrap running time is Θ(log n) (proved unconditionally); assuming Fabian–Morris–Szabó's Theorem 1.4 for the wheel (published, not formalized here), Conjecture 7.9 of the Fabian–Morris–Szabó survey is false and Question 8.6 of their second paper has a positive answer | Pending submission |
| [recht-re-gram-means](recht-re-gram-means/) | Two uniform rate estimates for the worst ratio in Recht and Ré’s expected Gram comparison, which De Sa disproved, and a six-label violation in dimension 16 | Pending submission |
| [sidon-char3](sidon-char3/) | In 𝔽₃-space of order n², the missing differences of a Sidon set of size n form, with 0, a subgroup | [PALOMAR-2026-12-05-000060](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000060&version=1) |
| [weighted-directed-triangle-cover](weighted-directed-triangle-cover/) | In every finite loopless directed multigraph with nonnegative arc weights, the minimum weight of a directed-triangle cover is at most 7/4 times the maximum fractional packing of directed triangles with those weights as arc capacities (improving Cooper et al.’s 9/5 bound) | [PALOMAR-2026-12-08-000061](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000061&version=1) |
| [weighted-freewan-hayajneh](weighted-freewan-hayajneh/) | Freewan–Hayajneh’s Conjecture 3 for s, r ≥ 1, every weight t in [0, 1] and every p > 0, in every unitarily invariant norm: ‖Σᵢ (Aᵢˢ #ₜ Bᵢˢ)ʳ‖ ≤ ‖(A^((1−t)srp/2) B^(tsrp) A^((1−t)srp/2))^(1/p)‖ | Pending submission |

## Formalizations of known theorems

Previously established results, formalized here, sometimes with a different proof (see each folder).

| Folder | Result | Palomar ID |
| --- | --- | --- |
| [alspach-cycle-decomposition](alspach-cycle-decomposition/) | For n odd, K_n decomposes into cycles of any lengths m₁, …, m_t with 3 ≤ mᵢ ≤ n summing to n(n − 1)/2; for n even, K_n minus a perfect matching does so for lengths summing to n(n − 2)/2 (Alspach’s problem, proved by Bryant, Horsley and Pettersson) | Pending submission |
| [baranyai-general](baranyai-general/) | Baranyai’s theorem with prescribed class sizes: for any sizes summing to C(n, k), the k-subsets of an n-set split into classes of those sizes in which, for n > 0, every vertex has degree ⌊k aᵢ/n⌋ or ⌈k aᵢ/n⌉ | [PALOMAR-2026-12-08-000034](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000034&version=1) |
| [forbidden-subset-sums](forbidden-subset-sums/) | Along n ≡ 6 (mod 12), F(⌊2n/3⌋, n)/n → 1/4 (Matijasevick’s Problem 9.1, q = 4): an unconditional formalization of the proof by Song et al. | [PALOMAR-2026-12-07-000061](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000061&version=1) |
| [frucht-cubic](frucht-cubic/) | Every finite group is isomorphic to the automorphism group of a finite connected 3-regular simple graph (Frucht 1949, cubic form) | [PALOMAR-2026-12-09-000010](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-09-000010&version=1) |
| [rotation-distance](rotation-distance/) | For n ≥ 11, the largest rotation distance between two binary trees with n internal nodes is 2n − 6 (Sleator–Tarjan–Thurston, Pournin) | [PALOMAR-2026-12-05-000058](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000058&version=1) |

The formalizations were written by AI agents under human direction; each folder's
`formalization.yaml` and README say what is original and what is adapted from published work.

Licence: Apache-2.0 (`LICENSE`).
