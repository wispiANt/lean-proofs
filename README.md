# lean-proofs

Lean 4 proofs and counterexamples by wispiANt. Most projects use Mathlib.
Each proof folder contains a complete, checked proof of the statement selected by `challenge_module` in its `comparator.json`.

[Open questions settled](#open-questions-settled) · [Partial progress](#partial-progress-and-related-results) · [Known theorems](#formalizations-of-known-theorems) · [Reading a proof](#reading-a-proof)

## Selected results

### Research contributions

- [Erdős’s matching conjecture for three disjoint sets](erdos-matching-three/). For every k ≥ 1 and n ≥ 3k, the proof classifies the largest families of k-subsets of an n-set with no three pairwise disjoint members.
- [Gyárfás–Lehel biclique bound](biclique/). For all sufficiently large k, some spanning k-colourings of complete bipartite graphs require 2k − 1 monochromatic components to cover all vertices, exceeding the proposed 2k − 2.
- [Fusible numbers](fusible-conjecture/). The proof settles Conjecture 7.1 of Erickson, Nivasch and Xu by showing that every fusible number in each of their intervals admits the prescribed fusion.
- [Frankl–Tokushige cross-intersection conjecture](grassmann-cross-intersection/). The proof gives the sharp product bound for cross-intersecting families of subspaces over finite fields in the conjectured dimension range and classifies equality.
- [Mixed Young inequality on the binary cube](youngcube/). With ordinary integer addition, the proof identifies exactly which pairs of input exponents give constant one at output exponent two, in every positive dimension.
- [Bollobás–Scott bipartitions](bollobas-scott-mixed-partition/). The asymptotic bound holds for simple hypergraphs with edges of size at most four, but fails for arbitrarily large examples with edges of sizes three and six.
- [Tree switching and main eigenvalues](tree-switching-zero/). Every finite tree with at least three vertices admits a single switching that makes all its adjacency eigenvalues main.
- [Fisk’s adjacent minors](fiskminors/). A single polynomial with positive coefficients gives determinant −1 in both of Fisk’s questions as printed.

### Two classical theorems in Lean

- [Alspach’s cycle decomposition problem](alspach-cycle-decomposition/). The Bryant–Horsley–Pettersson theorem characterizes which cycle lengths can partition the edges of a complete graph, after removing a perfect matching when the number of vertices is even.
- [Baranyai’s theorem](baranyai-general/). All k-subsets of an n-set can be split into classes of prescribed sizes so that within each class the numbers of appearances of any two elements differ by at most one.

## Open questions settled

These proofs answer an open question or settle a named case. For [Yuster’s Conjecture 1](fractional-triangle-decomposition/), Lean proves the fractional bound. The last step uses a published transfer theorem outside Lean.

<details>
<summary>Graphs, colourings and domination</summary>

| Folder | Result | Palomar ID |
| --- | --- | --- |
| [alon-three](alon-three/) | For every c < 1/2 and all sufficiently large n, an n-vertex graph of chromatic number three can have independence number greater than cn and require linearly many vertices to meet every maximum independent set (Alon, OWR 1/2022, Problem 5). | Pending submission |
| [spanning-tournament](spanning-tournament/) | Every (2k−1)-strong semicomplete digraph on at least 2k+1 vertices contains a spanning k-strong tournament for k ≥ 1 (Bang-Jensen–Jordán, Conjecture 2.3.4). | Pending submission |
| [nesetril-rodl-critical](nesetril-rodl-critical/) | For every k ≥ 5, arbitrarily large 4-connected k-critical graphs can have all (k−1)-critical subgraphs bounded in order by a constant depending only on k (Nešetřil–Rödl, Problem 4.32). | Pending submission |
| [stiebitz-critical](stiebitz-critical/) | For k ≥ 4 and n ≥ 1, every n-vertex subgraph of a k-critical graph occurs as an induced subgraph of a k-critical graph with at most (5k + 13)n vertices (Stiebitz, Problem 4.67). | Pending submission |
| [cubic-trd](cubic-trd/) | Every connected cubic graph has a total restrained dominating set of size at most half its order (Henning and Yeo, Conjecture 18.16). | Pending submission |
| [disjoint-trees](disjoint-trees/) | A tree with a rows and b columns embeds on prescribed shores if each host row has at least b neighbours and there are more than (a−1) times as many edges as host columns. The row bound is sharp for b ≥ 2. | Pending submission |
| [perfect-divisibility](perfect-divisibility/) | A finite odd-hole-free graph in which deleting any perfect induced subgraph leaves a maximum clique intact. This disproves Hoàng’s Conjecture 4.1 and answers Problem 8.2. | Pending submission |
| [karp-sipser](karp-sipser/) | Exact matching and coverage bounds away from c = e. Above e, the giant core has asymptotically fair parity independent of two cycle counts, and the core has positive limiting density. | Pending submission |
| [biclique](biclique/) | A proposed counterexample to the Gyárfás–Lehel bound and a formal proof of the spanning biclique cover formula 2k − 1 for all sufficiently large k (Hawranick–Luo, Question 1.9) | [PALOMAR-2026-12-19-000274](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000274&version=1) |
| [dispersion](dispersion/) | On a complete graph with all particles starting together, the probability that dispersion takes at least t rounds is nondecreasing in the number of particles from two onward, for every finite t. | Pending submission |
| [domatic-stars](domatic-stars/) | Forbidding an induced tree of diameter at most three forces the domatic number to grow with minimum degree, proving the sufficiency direction of Conjecture 3. | Pending submission |
| [induced-planar-turan](induced-planar-turan/) | Classification of forbidden induced graphs that allow planar triangulations and the exact induced planar Turán number for the six-vertex path. | Pending submission |
| [inducibility](inducibility/) | For every positive integer k, a clique minus one edge has at least k distinct strict non-global interior local maxima of its inducibility profile (a strengthening of Balogh, Lidický and Luo, Conjecture 8) | [PALOMAR-2026-12-20-000030](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000030&version=1) |
| [judicious-five-uniform](judicious-five-uniform/) | Every simple five-uniform hypergraph with m edges admits a bipartition with at most m/32 + 4m^(4/5) edges inside each part. The leading coefficient is sharp. | Pending submission |
| [kiraly](kiraly/) | For every k ≥ 1 a spanning k-coloring of a complete bipartite graph requires at least 2k − 4 monochromatic components to cover its vertices, proving Király’s lower bound of 2k − 4√k | Pending submission |
| [kneser-grundy](kneser-grundy/) | The Grundy domination number of the Kneser graph K(n,r) equals C(n−1,r−1) for every r ≥ 2 and n ≥ 3r (Campêlo–Severín conjecture) | [PALOMAR-2026-12-20-000027](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000027&version=1) |
| [locating-total-domination](locating-total-domination/) | Every finite twin-free graph on n vertices without isolated vertices has a locating-total dominating set of size at most 2n/3 (Foucaud–Henning Conjecture 1) | [PALOMAR-2026-12-20-000029](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000029&version=1) |
| [multipartite-gap](multipartite-gap/) | Both worst-case monochromatic component cover numbers are asymptotic to 2r exactly when log k = o(r), for k parts and r colours. The unrestricted four-colour maxima are 6, 5 and 4 for two, three and at least four parts, respectively. | Pending submission |
| [nikiforov-335](nikiforov-335/) | For each fixed k ≥ 2 and all sufficiently large n, the exact maximum adjacency Ky Fan k-norm among n-vertex trees and all trees attaining it (Nikiforov, Problem 3.35). | Pending submission |
| [nikiforov-448](nikiforov-448/) | For real p > 2 and n ≥ r ≥ 2, the balanced complete r-partite graph uniquely maximizes the adjacency Schatten p-norm among r-colorable graphs up to isomorphism. | [PALOMAR-2026-12-20-000031](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000031&version=1) |
| [pendant-wheel-bootstrap](pendant-wheel-bootstrap/) | Attaching a leaf at the hub of a six-spoke wheel lowers graph bootstrap running time from at least linear to Θ(log n). This refutes Fabian, Morris and Szabó’s Conjecture 7.9 and answers their Question 8.6. | Pending submission |
| [peng-yan](peng-yan/) | Near-rainbow Hamilton cycles in properly edge-coloured Dirac graphs and the balanced bipartite matching analogue, including equality at the degree threshold. The minimum-degree strengthening for cycles fails | [PALOMAR-2026-12-22-000020](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000020&version=1) |
| [perfect-matching-diameter](perfect-matching-diameter/) | In the perfect matching association scheme on K₂ₙ (n ≥ 2), every nonidentity relation graph is connected and none has larger diameter than the switch graph, whose diameter is n − 1 (Conjecture 30 of Gupta, Herman, Lacaze-Masmonteil, Maleki and Meagher); for n ≥ 5 every other relation has diameter at most n − 2 | Pending submission |
| [polygonhulls](polygonhulls/) | For every n ≥ 1 and k ≥ 5 except 6, an ordered chain attains the maximum convex hull area of n congruent regular k-gons with disjoint interiors connected by full sides. The result gives an exact finite optimization and the odd leading coefficient. | Pending submission |
| [rainbow-connection-surplus](rainbow-connection-surplus/) | There is a constant C (C = 512 works) such that every graph on at least two vertices with minimum degree at least n/2 + C has rainbow connection number at most 2 (Conjecture 6.1 of Barát, Boyadzhiyska and Freschi), with Ore-type and minimum-degree forms | Pending submission |
| [rainbow-diamonds](rainbow-diamonds/) | Every finite simple graph of maximum degree at most six has a proper 21-colour edge colouring in which every diamond (K4 minus an edge) is rainbow (Wang’s Conjecture 1.4 at degree six) | [PALOMAR-2026-12-07-000038](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000038&version=1) |
| [rainbow-p5](rainbow-p5/) | For four graphs with no rainbow path on five vertices, the largest possible minimum edge density tends to 153 − 108√2, with linear error in the edge count (Conjecture 36). | Pending submission |
| [rainbow-path-product](rainbow-path-product/) | For 2k graphs without a rainbow path on four vertices, the proposed construction is asymptotically optimal for the edge product exactly when k ≥ 4. | Pending submission |
| [rainbow-path-q5](rainbow-path-q5/) | Every properly edge-coloured subgraph of the five-dimensional cube with no rainbow path of five edges has at most 64 edges (Crawford–King–Spiro Conjecture 2, five-edge path in dimension five) | [PALOMAR-2026-12-07-000048](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000048&version=1) |
| [square-difference-graph](square-difference-graph/) | The graph on the integers joining numbers that differ by a nonzero square has finite induced subgraphs of arbitrarily large chromatic number and girth (Alweiss’s Conjecture 6.4) | [PALOMAR-2026-12-20-000091](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000091&version=1) |
| [threshold-prague](threshold-prague/) | The disjoint union of an edge and a four-clique has threshold Prague dimension four, exceeding the proposed bound of three. The bound fails for every order n ≥ 6 with n ≡ 2 modulo 4. | Pending submission |
| [tree-switching-zero](tree-switching-zero/) | A single switching makes every distinct adjacency eigenvalue main for any finite tree on at least three vertices. This settles the tree case of Problem 1.6 and leaves the connected regular graph case outside its scope | Pending submission |
| [tripartite-nw](tripartite-nw/) | For every odd q, a tripartite graph with 4q vertices per part and exactly 3q neighbors in each other part at every vertex has no triangle decomposition. This refutes the triangle case of Conjecture 1.3 of Barber, Kühn, Lo, Osthus and Taylor. | Pending submission |

</details>

<details>
<summary>Cycles, directed graphs and tournaments</summary>

| Folder | Result | Palomar ID |
| --- | --- | --- |
| [directed-location-domination](directed-location-domination/) | Every finite twin-free digraph on n vertices has a locating-dominating set T with 3\|T\| ≤ 2n + (number of sources), so \|T\| ≤ 2n/3 without sources and \|T\| ≤ ⌈2n/3⌉ in general, while the bound 2n/3 without rounding up fails with a source (the question in Section 8 of Foucaud, Heydarshahi and Parreau) | [PALOMAR-2026-12-20-000162](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000162&version=1) |
| [edge-disjoint-cycle-cover](edge-disjoint-cycle-cover/) | Conjecture 9.2 of Lo, Patel and Yıldız is false: for every k ≥ 3 and n ≥ 11 there is a digraph on n vertices with minimum semi-degree at least n/k that no family of edge-disjoint cycles covers, and there is a strongly connected such digraph on 12 vertices with minimum semi-degree 4 | Pending submission |
| [fractional-triangle-decomposition](fractional-triangle-decomposition/) | Every n-vertex tournament (n ≥ 3) has a full fractional triangle decomposition of transitive weight at least n(n−3)/6; hence Yuster's Conjecture 1 | [PALOMAR-2026-12-06-000069](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000069&version=1) |
| [odd-regular-cycle-edge](odd-regular-cycle-edge/) | Every finite simple (2k+1)-regular graph on n ≥ 1 vertices has an edge partition into at most n − 1 parts, each a single edge or a 2-regular subgraph (Conjecture 6.4 of Akbari, Aloni, Beikmohammadi and Clow) | Pending submission |
| [oriented-cycle-gaps](oriented-cycle-gaps/) | For every fixed k ≥ 3 and all sufficiently large n, some n-vertex oriented graph has τₖ ≥ (k/2)νₖ* + bₖn² for a constant bₖ > 0. This disproves the directed triangle conjecture of McDonald, Puleo and Tennenhouse and the directed cycle conjecture of Yuster. |
| [savchenko-tournament-cycles](savchenko-tournament-cycles/) | Reversing a directed triangle disproves Savchenko’s lower bound for eight cycles in regular tournaments. For seven cycles the upper bound holds for orders n ≥ 17, with equality exactly for doubly regular tournaments. | Pending submission |
| [tournament-diamonds](tournament-diamonds/) | A tournament on 17 vertices has 702 diamonds, exceeding the proposed bound of 700. Both the tournament and hypergraph bounds fail at infinitely many orders. | Pending submission |
| [tuza-tournaments](tuza-tournaments/) | In every tournament, the transitive triangles can be covered by at most twice as many arcs as the largest arc-disjoint packing has triangles (Tuza’s Problem 32, tournament case) | [PALOMAR-2026-12-07-000011](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000011&version=1) |
| [yuster-directed-c4](yuster-directed-c4/) | There is a finite loopless digraph in which the fewest arcs meeting every directed 4-cycle exceed twice the most arc-disjoint directed 4-cycles: a counterexample to Yuster’s Conjecture 1.5 at k = 4 | [PALOMAR-2026-12-08-000012](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000012&version=1) |
| [yuster-directed-cycles](yuster-directed-cycles/) | For each k ≥ 4 and every sufficiently large n, some n-vertex digraph has 2τₖ − kνₖ ≥ cₖ n² for a constant cₖ > 0, disproving Yuster’s Conjecture 1.5 in this range. | Pending submission |

</details>

<details>
<summary>Set families and intersection theorems</summary>

| Folder | Result | Palomar ID |
| --- | --- | --- |
| [asymmetric-covering](asymmetric-covering/) | For every fixed integer R ≥ 1, the minimum size of a binary asymmetric covering code of length n and radius R is asymptotic to 2^R R! 2^n/n^R (Cooper, Ellis and Kahng). | Pending submission |
| [ekns](ekns/) | For every alphabet of at least three letters, some largest symmetric intersecting family of length-eight words is not set-intersecting. This refutes the universal reading of the suggestion of Eberhard, Kahn, Narayanan and Spirkl (§4). | Pending submission |
| [cliqueintersecting](cliqueintersecting/) | Sharp size bound and equality cases for clique-intersecting k-uniform hypergraphs on n vertices when n ≥ t ≥ 4096 and 3 ≤ k ≤ t − 2 (Fang–Huang, Question 7.2) | Pending submission |
| [cross-biased](cross-biased/) | Exact maximum product and all maximizing pairs of cross-t-intersecting families for 1 ≤ t ≤ n and two Bernoulli biases strictly between zero and one half. Examples on 23 points and for every fixed t ≥ 2 show why blocks alone do not suffice. | Pending submission |
| [cross-uniform](cross-uniform/) | For every 1 ≤ t ≤ k ≤ n, the exact maximum product for two cross-t-intersecting families of k-sets and all maximizing pairs, including ties and the complement case. | Pending submission |
| [erdos-frankl-cross](erdos-frankl-cross/) | Sharp product bounds and equality cases for r ≥ 3 cross t-intersecting families on the full cube, for counting and common bias 0 < p ≤ 1/2. | Pending submission |
| [erdos-frankl-three](erdos-frankl-three/) | The sharp Erdős–Frankl bound for three-wise t-intersecting families of subsets of an n-set, with all equality cases for 1 ≤ t ≤ n. | [PALOMAR-2026-12-21-000130](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000130&version=1) |
| [unequal-bias](unequal-bias/) | Exact product bound and all equality cases for at least three cross-intersecting families with unequal biases when the omission probabilities sum to at least 5/2. | Pending submission |
| [erdos-matching-three](erdos-matching-three/) | Erdős’s matching conjecture for three pairwise disjoint sets holds for every rank k ≥ 1 and n ≥ 3k, with the extremal families characterised | [PALOMAR-2026-12-19-000273](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000273&version=1) |
| [frankl-traces](frankl-traces/) | Frankl’s bounded-VC antichain conjecture. For n ≥ 2d, an antichain on n points with VC dimension at most d has at most C(n,d) members. The proof also gives a stronger weighted bound. | Pending submission |
| [frankl-wang-diversity](frankl-wang-diversity/) | Frankl and Wang’s Conjecture 5.2 for n > 4k and the extension to n = 4k. For k ≥ 2 an intersecting family of k-subsets has diversity at most C(n−3, k−2). The proof also classifies equality | Pending submission |
| [frankl-wang-exact](frankl-wang-exact/) | Finite counterexamples to Frankl and Wang’s Conjecture 6.4 and Tokushige’s 2013 Conjecture 3 on uniform intersecting families. | [PALOMAR-2026-12-21-000120](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000120&version=1) |
| [frankl-wang-uniform](frankl-wang-uniform/) | Frankl and Wang’s Conjecture 6.4 for three-wise 2-intersecting uniform families, with all equality cases under the stated comparison. | Pending submission |
| [grassmann-cross-intersection](grassmann-cross-intersection/) | Frankl and Tokushige’s Conjecture 8.1: r-cross-intersecting families of subspaces of positive dimensions 1 ≤ k_i ≤ (r−1)n/r over a finite field have product of sizes at most ∏ [n−1, k_i−1]_q, with additional equality, width and weighted product results | Pending submission |
| [intersecting-symmetric-differences](intersecting-symmetric-differences/) | Proves Frankl, Kiselev and Kupavskii’s Conjecture 17 for n > 10k, includes n = 10k, and characterizes equality for k ≥ 1. | [PALOMAR-2026-12-20-000086](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000086&version=1) |
| [lee-siggers-tokushige](lee-siggers-tokushige/) | The Lee–Siggers–Tokushige product bound in its full binomial tail formulation, with all equality cases. For two cross-t-intersecting families with a common bias, the second theorem gives the exact maximum and all maximizing pairs in every dimension and at every bias. | Pending submission |
| [pach-tardos](pach-tardos/) | Pach–Tardos Conjecture 3 for arbitrary alphabet sizes with all maximizing pairs, and Wu–Feng Problem 4.2 through probability one half with all equality cases | Pending submission |
| [maximal-intersecting-degree-ratio](maximal-intersecting-degree-ratio/) | A counterexample to Conjecture 2.3 on the maximum degree ratio in maximal intersecting families, with growth bounds and an eventual exact formula at fixed rank. | Pending submission |
| [threewise](threewise/) | A common bound of 2^(n − c n^(1/21)) for three-wise intersecting families that are regular and increasing or transitive | [PALOMAR-2026-12-20-000041](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000041&version=1) |
| [tokushige-brace-daykin](tokushige-brace-daykin/) | The exact biased Brace–Daykin maximum for r ≥ 2, n ≥ r+1 and 1/r ≤ p ≤ 1/2, and its limit as n grows. | Pending submission |
| [tokushige-disproof](tokushige-disproof/) | Three families on three points exceed the common-star product conjectured by Tokushige immediately after Theorem 4. The theorem itself remains intact. | [PALOMAR-2026-12-21-000129](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000129&version=1) |
| [tokushige-biased](tokushige-biased/) | Tokushige’s three-wise biased conjecture for 2 ≤ t ≤ 14 and the sharp product bound for three cross families for all t ≥ 2, including equality at the critical bias. | Pending submission |
| [tokushige-near-half](tokushige-near-half/) | Sharp bounds and equality cases for multiply intersecting uniform families near half density and for antichains. Resolves both of Tokushige’s 2007 conjectures. | [PALOMAR-2026-12-19-000286](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000286&version=1) |
| [tokushige-shifts](tokushige-shifts/) | A six-point counterexample to Tokushige’s shifting Conjecture 3 and Lemma 4 in arXiv:2304.13466v3. Three shifts carry a maximal 3-wise intersecting family of 13 sets into a proper subfamily of a 20-set model. | Pending submission |
| [tokushige-strong](tokushige-strong/) | Strong stability for three-wise t-intersection for t ≥ 4 through the critical bias, including the tie and the cross-family product form. | Pending submission |
| [tokushige-supercritical](tokushige-supercritical/) | Counterexamples to the finite weighted formula in Tokushige’s Conjecture 2 on six and eleven points. For each r ≥ 3 and fixed (r−1)/r < p < 1, every proposed block falls short on all sufficiently large multiples of r when t = 1. The limiting value remains one. | Pending submission |
| [tokushige-threshold](tokushige-threshold/) | The sharp nontrivial three-wise t-intersection bound for t ≥ 4 and n ≥ t+3 through the critical bias, reading R, F₁ and F₂ as separate competitors in arXiv:2304.13466v3. | Pending submission |
| [weighted-fano-diversity](weighted-fano-diversity/) | Frankl and Wang’s question after Theorem 5.1: for k ≥ 3, 3/2 ≤ C < 7/3 and (7 − 3C)n ≥ 10^18 k, the maximum C-weighted diversity of an intersecting k-uniform family on [n] and every family attaining it, under a linear constraint on n | Pending submission |

</details>

<details>
<summary>Hypergraphs and designs</summary>

| Folder | Result | Palomar ID |
| --- | --- | --- |
| [bollobas-scott-mixed-partition](bollobas-scott-mixed-partition/) | The Bollobás–Scott bipartition bound for hypergraphs with mixed edge sizes (display (19) of Bollobás and Scott 2002; Conjecture 1.4 of Lin and Zeng) fails at rank six, with arbitrarily large counterexamples, and holds for simple hypergraphs with edges of sizes 1 to 4, giving display (14) of Bollobás and Scott for k = 2, r = 4 on simple hypergraphs | [PALOMAR-2026-12-19-000287](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000287&version=1) |
| [judicious-uniform](judicious-uniform/) | For fixed positive integers r and k, every simple r-uniform hypergraph with m edges has a k-coloring with at most m/k^r + o(m) edges entirely in each color class (Bollobás and Scott, 2002, display (14)). | Pending submission |
| [bollobas-thomason](bollobas-thomason/) | The Bollobás–Thomason conjecture for all ranks, with a sharp weighted bound for mixed edge sizes and a characterization of equality. A triple star refutes the Bollobás–Scott asymptotic meeting conjecture for four classes. | Pending submission |
| [chao-yu-52](chao-yu-52/) | The ratio for good four-sets in Chao and Yu’s Question 5.2 has supremum 3/2. Every finite instance with positive denominator lies strictly below it, and balanced families attain the finite bound in every rank k ≥ 2. | Pending submission |
| [loomplanes](loomplanes/) | Conjecture 3.4 of Looms holds, including the equality classification. For Question 3.2 the value r with r + 1 families is attainable exactly when an affine plane of order r exists, for r ≥ 2. | Pending submission |
| [multicolor-turan](multicolor-turan/) | A six-vertex triple system satisfies the single-edge deletion condition but violates the multicolor equality in Cheng, Gerbner and Zhang’s Conjecture 1.8. | Pending submission |
| [matching-deletion](matching-deletion/) | For every rank r ≥ 3, one r-partite r-uniform hypergraph defeats every choice in Clow, Haxell and Mohar’s Conjecture 4.3. The construction realizes the minimum deletion cost D(k) = min(rk, C+k) simultaneously for all drops k from one to the matching number. | Pending submission |
| [bipartite-unique-domination](bipartite-unique-domination/) | Exact maximum edge count for bipartite graphs without isolated vertices and with a unique minimum dominating set of size at least two, including connected constructions attaining the bound. | Pending submission |
| [nonclustered-colourability-threshold](nonclustered-colourability-threshold/) | A nonclustered sequence of 3-uniform hypergraphs satisfying (A4) with r = 2 whose random induced subhypergraph is not 2-colourable with probability tending to 1 at some p = o(p_H): a negative answer to Problem 2.12 of Friedgut, Kuperwasser, Samotij and Schacht for s = 3, r = 2 | Pending submission |
| [regular-hypergraph-vacancy](regular-hypergraph-vacancy/) | For every fixed k ≥ 3, a uniformly random matching of an n-vertex d-regular linear k-uniform hypergraph leaves (1 + o(1)) n d^(−1/k) vertices uncovered in expectation, for every order n (Question 9.2 of H. Lee, arXiv:2611.17197) | Pending submission |
| [sarvate-zhang-embedding](sarvate-zhang-embedding/) | For m ≥ 3 groups, m ≡ 1, 3 (mod 6), group size n ≡ 5 (mod 6) and index λ ≡ 1, 5 (mod 6), the least number of added points needed to embed every group-divisible triple system into a balanced triple system of the same index, with repeated blocks allowed (the open case of Sarvate and Zhang 2024) | Pending submission |
| [shan-linear](shan-linear/) | A counterexample to the universal inequality in Shan’s Problem 8.3. At rank 5544 every transversal of the constructed hypergraph has at least 5273 vertices, while the proposed bound allows at most 5252. | Pending submission |
| [west-transversal-bound](west-transversal-bound/) | Henning and Yeo’s Conjecture 12 on the West bound. Every k-uniform hypergraph of maximum degree at most three has transversal number at most n/k + m/6, for every k ≥ 2 | [PALOMAR-2026-12-20-000089](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000089&version=1) |

</details>

<details>
<summary>Additive combinatorics, finite fields and groups</summary>

| Folder | Result | Palomar ID |
| --- | --- | --- |
| [green-24-affine](green-24-affine/) | For every n ≥ 1, the maximum number of affine copies of {0,1,3} in n integers, counting both signs of the step, is ⌊n²/3⌋ − n + 1 with one additional copy at n = 7 (Green, Problem 24). | Pending submission |
| [cyclic-restricted-doubling](cyclic-restricted-doubling/) | Exact minimum size of the restricted double sum of an m-element subset of ℤ/n for 3 ≤ m ≤ n, correcting Bajnok’s formula after Romman’s counterexample | [PALOMAR-2026-12-20-000026](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000026&version=1) |
| [cyclicprob](cyclicprob/) | Cyclic probabilities of finite groups are nowhere dense and have an isolated accumulation point (the case 1/2 follows from Chatterjee and Das) | Pending submission |
| [abelian-squares](abelian-squares/) | For each fixed alphabet of at least two letters, the maximum number of nonequivalent abelian squares in a length n word grows faster than n^(3/2), refuting two proposed bounds. | Pending submission |
| [range-sum-degree-gap](range-sum-degree-gap/) | For nonconstant polynomials of range sum p over an odd prime field, the sharp uniform degree bound outside the two extremal families is 5(p−1)/9. The exact eventual 2(p−1)/3 bound fails | Pending submission |
| [restricted-sumsets-critical-line](restricted-sumsets-critical-line/) | For each fixed positive degree cap the maximum number of missing residues at total size at least p is Θ(log p). For Duan, Ouyang and Wang’s Question 4.2 the exact maximum loss is determined at and above an explicit sufficient gap cutoff for sufficiently large primes. | [PALOMAR-2026-12-20-000165](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000165&version=1) |
| [sidorenko-systems-f3](sidorenko-systems-f3/) | Two systems of linear equations over F₃ that are Sidorenko, answering Questions 5.4 and 5.5 of Kamčev, Liebenau and Morrison | Pending submission |
| [zero-sum-regularity](zero-sum-regularity/) | For homogeneous equations of fixed arity k ≥ 3 with nonzero integer coefficients, zero-sum regularity modulo k is equivalent to two-color regularity and strictly weaker than k-color regularity (Huicochea–Montejano, Problems 1–3) | [PALOMAR-2026-12-20-000083](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000083&version=1) |

</details>

<details>
<summary>Discrete geometry and finite point sets</summary>

| Folder | Result | Palomar ID |
| --- | --- | --- |
| [valtr-lines](valtr-lines/) | For fixed D ≥ 1, every sufficiently large set of n points in the plane with minimum spacing at least 1 and diameter at most D√n spans Ω_D(n²) pairwise essentially different lines (Valtr, Conjecture 5). | Pending submission |
| [goaoc-order](goaoc-order/) | Goaoc’s Question 6, for every n ≥ 2⁸⁸. For n independent samples from any planar probability measure giving every line mass zero, some unlabelled order type has probability strictly greater than 2ⁿ times that of another realizable type. | Pending submission |
| [brass-three-four](brass-three-four/) | Lopez-Campos’s prediction that the Brass number Br(3,4) is infinite: for every m there is a finite set in ℝ⁴ whose diameter graph stays non-3-colourable after deleting any set of at most m points | [PALOMAR-2026-12-20-000085](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000085&version=1) |
| [bukh-matousek](bukh-matousek/) | Bukh and Matoušek’s Question 2. A terminating algorithm decides the Erdős–Szekeres property for finite families of rational semialgebraic predicates on real vectors, with dimension supplied as input and possibly different positive arities | Pending submission |
| [chan-pak-three-polytopes](chan-pak-three-polytopes/) | Chan and Pak, §10.8. Three distinct totally unimodular polytopes suffice for Alexandrov–Fenchel equality hardness. A polynomial hierarchy decision procedure would collapse the hierarchy to a finite level. The repeated polytope has codimension one. | Pending submission |
| [evans](evans/) | Evans and Saeedi’s Conjecture 4 fails for both fixed and reoptimized paths. The ratio of positive optima across starting levels is unbounded. | Pending submission |
| [evenhulls](evenhulls/) | Exact maximum convex hull area, in units of one cell, for n regular congruent k-gons connected along full edges with disjoint interiors, for every n ≥ 1 and even k ≥ 8 | Pending submission |
| [half-diameter-subsets](half-diameter-subsets/) | For every n ≥ 2 there is an n-point planar set of diameter 1 in which every subset of diameter at most 1/2 has at most ⌈(n + 1)/7⌉ points, so Conjecture 21 of Dumitrescu and Lángi, g(n) = n/6 − O(1), is false; the construction is close to Bezdek and Henderschedt's Example 2 | Pending submission |
| [kalai-cascade](kalai-cascade/) | 117 distinct points in dimension 13 have shifted dimension sum at most 116 and refute both unrestricted forms of Kalai’s cascade conjecture | Pending submission |
| [kalai-general-position](kalai-general-position/) | For finite sets in general position, Reay’s dimension bound for Tverberg loci implies Kalai’s cascade inequality. Both hold in every dimension. | Pending submission |
| [kurz](kurz/) | Kurz’s Conjecture 11.13 on splitting binary divisible point sets into disjoint subspaces for a multiplier tending to infinity | Pending submission |
| [rado-plane-selection](rado-plane-selection/) | Pairwise disjoint selections cover at least 100/829 of the union area for axis-parallel squares and 5/39 for disks of arbitrary radii (Dall’Ara–Dumitrescu, §7.2(3)) | Pending submission |
| [separableballs](separableballs/) | Minimum convex hull volume for totally separable unit balls in dimensions 3–41 (Bezdek–Lángi, Conjecture 3, with 5–41 following from Stolzenberg) | Pending submission |

</details>

<details>
<summary>Matrices, operators and inequalities</summary>

| Folder | Result | Palomar ID |
| --- | --- | --- |
| [badea-real-invariant](badea-real-invariant/) | A bounded operator on a real Hilbert space with no nontrivial closed invariant subspace and no commuting bounded square root of −I, whose complexification has exactly two minimal nonzero closed invariant subspaces (Badea, Remark 4.4) | Pending submission |
| [balan-wang-conjecture](balan-wang-conjecture/) | Counterexamples to both versions of Balan and Wang’s Conjecture 5.2 on the least singular value of square column submatrices, already with three extra columns. | Pending submission |
| [bourin-monotone-pair](bourin-monotone-pair/) | For a monotone pair A, B of positive semidefinite matrices and normal Z, ‖AZB‖ ≤ 2‖ZAB‖ in every Ky Fan norm and every symmetric gauge of the singular values, ‖AZB‖₁ ≤ √3‖ZAB‖₁, and 2 is sharp for each fixed positive Ky Fan index (Cao’s Question 6.4) | [PALOMAR-2026-12-20-000081](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000081&version=1) |
| [bunger-row-norm](bunger-row-norm/) | For n ≥ 2, Bünger’s conjecture gives a nonzero x with \|Ax\| ≥ \|x\| entrywise for every real n × n matrix A whose rows all have Euclidean norm at least √(n−1). For n ≥ 3, strict expansion fails only for Rump’s staircase matrix up to signs and a common permutation | [PALOMAR-2026-12-20-000084](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000084&version=1) |
| [chet](chet/) | Every Chet matrix of Construction 4.27 is entrywise nonnegative for n ≥ 2 (Mehta’s Conjecture 4.37) | Pending submission |
| [fiskminors](fiskminors/) | Fisk’s Questions 5 and 6 (d = 1) give −1 on a stable pencil as printed. The sign-corrected adjacent minors satisfy a real-rootedness theorem with an exact criterion for vanishing | [PALOMAR-2026-12-20-000025](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000025&version=1) |
| [kkt-muirhead](kkt-muirhead/) | Kato–Kosuda–Tokushige Conjecture 2 holds for every r ≥ 3 and all nonnegative real inputs, with equality exactly when all inputs are equal. | Pending submission |
| [krivine](krivine/) | The normalized Krivine parameter on the closed unit square has minimum arsinh(1), attained only at the origin. | [PALOMAR-2026-12-20-000088](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000088&version=1) |
| [mehta-expansion](mehta-expansion/) | For doubly stochastic matrices of size n ≥ 2 with positive spectral gap, the infimum of expansion divided by the gap lies between 1/(4n) and 2/n (Mehta’s Question 2). | Pending submission |
| [youngcube](youngcube/) | Complete constant-one region for the mixed Young inequality at output exponent two on the binary cube in each positive dimension | [PALOMAR-2026-12-20-000082](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000082&version=1) |
| [zhang-row-norm](zhang-row-norm/) | For n ≥ 2, the exact criterion on positive row norms ensuring that every real n × n matrix A with those norms admits a nonzero x with &#124;(Ax)ᵢ&#124; ≥ &#124;xᵢ&#124; for all i (Zhang, Conjecture 1.13 and converse). | Pending submission |

</details>

<details>
<summary>Permutations, partitions, compositions and fusible numbers</summary>

| Folder | Result | Palomar ID |
| --- | --- | --- |
| [myers-monotone](myers-monotone/) | Myers’ Conjecture 2. For every positive k and n, the minimum number of monotone subsequences of length k+1 in a permutation of n elements is attained by k balanced decreasing blocks. | Pending submission |
| [anti-ramsey-partitions](anti-ramsey-partitions/) | Exact maximum number of colours on the proper nonempty subsets of an r-element set that avoids a rainbow partition, for every r ≥ 5 (Janjić, Kamčev and Tukara, Question 6.1) | Pending submission |
| [necklace-cuts](necklace-cuts/) | For every constant C, some k-colour necklace requires more than k + C cuts at a step of every fair flipping sequence (Alon et al., Question 4.11, second part) | Pending submission |
| [crim-conway-pair](crim-conway-pair/) | In CRIM, a partition has Conway pair (1,0) exactly when its boundary word lies in an explicit three-family regular language (Bašić–Gottlieb–Krnc Question 4), with the counts by boundary length and normal value one on all even boundaries | [PALOMAR-2026-12-20-000090](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000090&version=1) |
| [fusible-conjecture](fusible-conjecture/) | For a fusible number x with successor y, every fusible number in the n-th window of [x+1, y+1) is the fusion of the n-th successor of x with a fusible partner: every fusible number is meek (Erickson–Nivasch–Xu Conjecture 7.1) | Pending submission |
| [saganmodal](saganmodal/) | Modal chain decompositions for every principal ideal of strong compositions, including rectangles (Sagan, Question 3.6) | Pending submission |

</details>

<details>
<summary>Complex analysis</summary>

| Folder | Result | Palomar ID |
| --- | --- | --- |
| [harmonic-inner-radius](harmonic-inner-radius/) | The harmonic inner radius of the unit disk is at least 1/1000, and the sharp dilatation asymptotic is R(L) ∼ (9L/2)^(1/4) as L decreases to zero. | Pending submission |

</details>

## Partial progress and related results

These projects give new bounds, special cases or extensions. Some asymptotic conclusions use additional theorems outside Lean.

<details>
<summary>Graphs, trees and tournaments</summary>

| Folder | Result | Palomar ID |
| --- | --- | --- |
| [aharoni-berger](aharoni-berger/) | For every ε > 0 and all sufficiently large n, any n bipartite matchings of size at least n + (√2 + ε)√n admit a full rainbow matching. With size n, a rainbow of size at least n − (1/√2 + ε)√n exists. [Proof](aharoni-berger/informal-proof.md) | Pending submission |
| [scott-exact](scott-exact/) | Finite-exception form of Scott’s Conjecture 4.4. For each fixed r ≥ 4 and all sufficiently large m, every simple r-uniform hypergraph with m edges admits a bipartition with at most m/2^r edges inside each part. | Pending submission |
| [cancellative-counterexamples](cancellative-counterexamples/) | For every r ≥ 8, a cancellative family of r-sets on 4r−2 points exceeds the balanced r-partite bound conjectured by Bollobás. For each fixed r ≥ 9, the bound fails for all sufficiently large orders. See [Shearer’s construction and related work](cancellative-counterexamples/#mathematical-sources). | Pending submission |
| [cancellative-five-exact](cancellative-five-exact/) | For every n, the largest cancellative family of five-element subsets has size $\prod_{i=0}^4\lfloor(n+i)/5\rfloor$. Equality holds precisely for the complete balanced five-partite family up to relabeling. See the [prior attribution](cancellative-five-exact/#source-and-scope). | Pending submission |
| [cancellative-five](cancellative-five/) | Cancellative five-uniform hypergraphs have Turán density 24/625. The balanced complete five-partite construction is optimal whenever 5 divides n and for all sufficiently large n. See [the all-order theorem](cancellative-five-exact/) for the exact value and equality cases. | Pending submission |
| [asymptotic-tt3-packing](asymptotic-tt3-packing/) | Every sufficiently large tournament admits arc-disjoint transitive triples covering all but a vanishing fraction of its arcs. | Pending submission |
| [diameter-three-orientation-threshold](diameter-three-orientation-threshold/) | For n ≥ 10000, the least size forcing an orientation of diameter at most three among bridgeless graphs of order n is C(n−2,2) + 4, with a bridgeless obstruction of size C(n−2,2) + 3 for every n ≥ 5, sharp for n ≥ 10000 (the exact value at d = 3 for large n; Boriboon–Kittipassorn’s Conjecture 4 fails there) | [PALOMAR-2026-12-20-000122](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000122&version=1) |
| [directed-c4-packing](directed-c4-packing/) | Every Eulerian orientation of K_{r,c} has fractional directed-4-cycle packing number rc/4 and, for r ≤ c, at least (rc/4)(1 − √(2r/c)) arc-disjoint directed 4-cycles; every regular tournament on n vertices has a fractional directed-4-cycle packing of weight at least n(n − 3)/8 | [PALOMAR-2026-12-09-000043](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-09-000043&version=1) |
| [directed-cycle-cover-factor](directed-cycle-cover-factor/) | For directed k-cycles, the optimal arc-cover to fractional packing factor divided by k converges to a constant in (0.539, 0.545]. | Pending submission |
| [erdos-rothschild-conditional](erdos-rothschild-conditional/) | Conditional on Theorem 5.2 and the perfect-colouring part of Theorem 2.12 of the same paper (published, not formalized here), Pikhurko and Staden’s Conjecture 1.14 on the Erdős–Rothschild problem for (k+1, k) holds for every k ≥ 3; the numerical comparison is proved unconditionally | Pending submission |
| [exact-tt3-packing](exact-tt3-packing/) | For all sufficiently large n, the minimum over n-vertex tournaments of the maximum number of arc-disjoint transitive triples is ⌈n(n−3)/6⌉. Exactly the balanced cyclic blow-ups attain it. | Pending submission |
| [fractional-tt3-packing](fractional-tt3-packing/) | Every n-vertex tournament has a fractional packing of transitive triples of weight at least ⌈n(n−3)/6⌉; hence n²/6 − o(n²) arc-disjoint transitive triples | [PALOMAR-2026-12-05-000016](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000016&version=3) |
| [fractional-tt4-packing](fractional-tt4-packing/) | Every n-vertex tournament has fractional TT4 packing number at least (3/4)(C(n,2) − t₇(n)); for n ≤ 16 the minimum is C(n,2) − t₇(n). An informal transfer gives at least (3/56)n² − o(n²) arc-disjoint TT4s asymptotically | [PALOMAR-2026-12-14-000053](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000053&version=1) |
| [tournament-cycle-maxima](tournament-cycle-maxima/) | Partial answer to Savchenko (14). We characterize five-cycle maximizers at admissible odd orders from seven and prove the six-cycle bound for all tournaments from seven. A joint inequality bounds the six-cycle gap by n(n−1)(3n−8)/96 for n ≥ 9 admitting a nearly doubly regular tournament. For fixed m ≥ 5 with 4 ∤ m, every maximizer is doubly regular at sufficiently large admissible orders n ≡ 3 mod 4. | Pending submission |
| [tree-switching](tree-switching/) | Every finite tree admits a switching whose non-main eigenvalues lie in a fixed finite set and have bounded total multiplicity, independent of the tree. The [zero-miss result](tree-switching-zero/) strengthens this for trees with at least three vertices | [PALOMAR-2026-12-19-000288](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000288&version=1) |
| [weighted-directed-triangle-cover](weighted-directed-triangle-cover/) | In every finite loopless directed multigraph with nonnegative arc weights, the minimum weight of a directed-triangle cover is at most 7/4 times the maximum fractional packing of directed triangles with those weights as arc capacities (improving Cooper et al.’s 9/5 bound) | [PALOMAR-2026-12-08-000061](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000061&version=1) |

</details>

<details>
<summary>Set families, sumsets and the discrete cube</summary>

| Folder | Result | Palomar ID |
| --- | --- | --- |
| [biased-many](biased-many/) | For common bias p > 1/2 and 1 ≤ t ≤ n, the sharp product and equality cases for r cross t-intersecting families when r(1−p) ≥ 5/2. The single-family maximum and equality cases hold for all residues when r(1−p) ≥ 5. | Pending submission |
| [critical-sum-product](critical-sum-product/) | Frankl–Tokushige Problem 12.11 when the omission probabilities sum to one. Score tables determine the limiting product for every t ≥ 1. For t ≥ r it equals a Gaussian maximum that no finite tuple attains. | Pending submission |
| [erdos-kleitman-four](erdos-kleitman-four/) | Chi and Wang’s Conjecture 1.4 in the case s = 4, n = 4k + 1: the exact maximum size of a family of subsets of a (4k+1)-set with no four pairwise disjoint members, with every maximizer classified | [PALOMAR-2026-12-20-000087](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000087&version=1) |
| [erdos-kleitman-saturation](erdos-kleitman-saturation/) | For sufficiently large r, the Erdős–Kleitman saturation bound holds with both equality cases for families invariant under permutations within r blocks of size at least r. | Pending submission |
| [fang-huang](fang-huang/) | Subcubes minimize every nonnegative nondecreasing concave Hamming cost at densities 1/2, 1/4, 1/8 and 1/16 (Fang–Huang, Question 3.2) | Pending submission |
| [first-failure](first-failure/) | In the [Frankl–Wang counterexamples](frankl-wang-exact/), the second block family beats the star. The first strict win can occur at any prescribed index h ≥ 2, both for product measures and on sufficiently large uniform layers at the corresponding density. | Pending submission |
| [frankl-finite-exceptions](frankl-finite-exceptions/) | For all but finitely many pairs (r, t) with r ≥ 3 and t ≥ 1, Frankl’s uniform intersection bound holds with all equality cases for every t ≤ k ≤ (r−1)n/r. The exceptional pairs are unidentified. | Pending submission |
| [frankl-kupavskii-two](frankl-kupavskii-two/) | Frankl and Kupavskii’s Conjecture 2 for matching number exactly two and covering number greater than two, with the exact maximum and attainment for k ≥ 2 and n ≥ 2k | Pending submission |
| [linear-five-transversals](linear-five-transversals/) | Henning and Yeo’s Conjecture 18.6 for linear five-uniform hypergraphs. With at least one edge, 3520τ < 580n + 735m and 44τ < 9n + 7m. The weak inequality includes the empty family. | Pending submission |
| [most-frequent-sumset-sizes](most-frequent-sumset-sizes/) | Questions 1 and 2 of Awan, Miller, Nguyen, Senger and Wong on the most frequent sizes of hA: for k ≥ 4 the h most frequent sizes are the expected list once q > c_k h^(2k−4) (improving the exponent 2k−1 of their Remark 4.2), the proportion of B_h-sets tends to 1 exactly when h = o(q^(1/(k−2))), and for h = 2, k = 4 the Question 2 quantity has a strict peak at every q = 12n+1 (n ≥ 3), so it is not eventually monotone | Pending submission |
| [one-symbol](one-symbol/) | For growing alphabets with k² log(k)/n tending to a positive constant, a one-letter construction preserves site symmetry and incurs at most o(n/k) additional logarithmic loss for intersecting word families of loss O(n/k). | Pending submission |
| [plagne-restricted-doubling](plagne-restricted-doubling/) | Plagne’s restricted doubling inequality holds for finite abelian groups with cyclic odd part. The general case follows conditionally from Wang’s Proposition 6.1. | Pending submission |
| [positive-drift-product](positive-drift-product/) | Frankl–Tokushige Problem 12.11 for r ≥ 2 and 1 ≤ t ≤ n when the omission probabilities sum to more than one. An exact finite formula gives the maximum product and all maximizers. | Pending submission |
| [sidon-char3](sidon-char3/) | In 𝔽₃-space of order n², the missing differences of a Sidon set of size n form, with 0, a subgroup | [PALOMAR-2026-12-05-000060](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000060&version=1) |
| [truncatedkatona](truncatedkatona/) | Leading asymptotic of the threshold for truncated Katona families for each fixed t ≥ 2, leaving the exact threshold open | Pending submission |

</details>

<details>
<summary>Discrete geometry and finite point sets</summary>

| Folder | Result | Palomar ID |
| --- | --- | --- |
| [erdos-hammer-838](erdos-hammer-838/) | Erdős–Hammer #838. For the minimum number F(n) of convex subsets of n planar points in general position, log₂ F(n) / (log₂ n)² tends to a computable constant c with 3/8 ≤ c ≤ 0.45373338733412. Its exact value remains open. | [PALOMAR-2026-12-23-000009](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000009&version=1) |
| [monochromatic-four-holes](monochromatic-four-holes/) | An 86-point drawing avoids empty monochromatic convex quadrilaterals, so any universal threshold is at least 87. The bound of 86 is sharp under two balanced split levels. | Pending submission |

</details>

<details>
<summary>Matrices and norm inequalities</summary>

| Folder | Result | Palomar ID |
| --- | --- | --- |
| [barvinok-permanent](barvinok-permanent/) | Sharp upper bound for row-stochastic permanents when the squared Frobenius budget per row is at most 10⁻⁹. For positive integer budgets dividing the order, equality characterizes uniform blocks of equal size (Barvinok–Samorodnitsky, Oberwolfach Report 44/2008, §9). | Pending submission |
| [brualdi-interchange-diameter](brualdi-interchange-diameter/) | For r × c binary matrices with equal row and column sums, the interchange distance is at most rc/4 minus an agreement term plus o(rc), uniformly in the margins and the aspect ratio, and the agreement correction is sharp to leading order; for every size it is at most (2 − π²/6)rc < 0.3551rc. Brualdi's exact rc/4 conjecture remains open | Pending submission |
| [brualdi-shen-stability](brualdi-shen-stability/) | For positive even m ≤ n, every Eulerian orientation of Kₘ,ₙ decomposes into directed four-cycles if m⁶ ≤ 2n. For sufficiently large m, any counterexample lies within 390 mn m^(−1/400000) edits of a balanced paired signed staircase. | — |
| [cao](cao/) | Extending [the gauge bound](bourin-monotone-pair/), the constant 2 in Cao’s Question 6.4 holds directly for every two-sided unitarily invariant matrix norm, every monotone positive semidefinite pair and every normal middle matrix. | Pending submission |
| [deb-sokal-order-four](deb-sokal-order-four/) | For every real r ≥ 1, all minors of size at most four of the higher-order Eulerian triangle and its shifted reversal are nonnegative, with exact criteria for strict positivity at arbitrary row and column indices | [PALOMAR-2026-12-22-000019](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000019&version=1) |
| [duchi-expected-norm-amgm](duchi-expected-norm-amgm/) | Duchi’s expected operator norm comparison for m draws from n matrices (1 ≤ m ≤ n). For real PSD matrices the bound holds through three draws and fails for some families when m ≥ 5 or when m = 4 and n ≥ 5. This package leaves m = n = 4 open for general PSD matrices. For orthogonal projections the bound holds universally exactly when m ≤ 3 or when m = 4 and n ≤ 7. The four-draw constant is sharp for n ≥ 96. | Pending submission |
| [duchi-four-psd](duchi-four-psd/) | For four real or complex positive semidefinite matrices, the mean operator norm over all 24 orderings is at most the mean over all 256 words. The proof gives a quantitative gap, characterizes equality and proves stability. | — |
| [noncommutative-amgm-four-factors](noncommutative-amgm-four-factors/) | Noncommutative AM–GM inequalities for two, three and four positive semidefinite factors across seven families, including four-factor cases of Recht and Ré’s conjecture | Pending submission |
| [four-factor-invariant-norms](four-factor-invariant-norms/) | Four-factor noncommutative AM–GM for every unitarily invariant norm and every family of n ≥ 4 positive semidefinite matrices, with equality criteria for Ky Fan sums | Pending submission |
| [quadratic-signs](quadratic-signs/) | For centered quadratic forms in independent fair signs, each closed tail has probability above 2/15. For nonzero forms each strict tail has probability at least 1/8, with equality characterized. | Pending submission |
| [recht-re-gram-means](recht-re-gram-means/) | Two uniform rate estimates for the worst ratio in Recht and Ré’s expected Gram comparison, which De Sa disproved, and a six-label violation in dimension 16 | Pending submission |
| [simultaneous-cubes](simultaneous-cubes/) | Square integer matrices with every entry at least 2 and determinant 1 both before and after entrywise cubing exist for every order n ≥ 4. There are infinitely many for each fixed n ≥ 6. Order 3 remains outside this result. | Pending submission |
| [stabilizer-extent-gap](stabilizer-extent-gap/) | For two unit n-qubit states, the maximum stabilizer extent ratio lies between $2^{n-O(\sqrt n)}$ and $O(2^n/n^2)$ (Heimendahl et al., Oberwolfach Report 49/2021, p. 2682). | Pending submission |
| [weighted-freewan-hayajneh](weighted-freewan-hayajneh/) | Freewan–Hayajneh’s Conjecture 3 for s, r ≥ 1, every weight t in [0, 1] and every p > 0, in every unitarily invariant norm: ‖Σᵢ (Aᵢˢ #ₜ Bᵢˢ)ʳ‖ ≤ ‖(A^((1−t)srp/2) B^(tsrp) A^((1−t)srp/2))^(1/p)‖ | Pending submission |

</details>

<details>
<summary>Permutation groups</summary>

| Folder | Result | Palomar ID |
| --- | --- | --- |
| [cameron-greedy](cameron-greedy/) | For Sₙ and Aₙ acting on r-subsets with 2 ≤ r < n/2, every greedy base has length strictly less than five times the minimum base size, including all choices among tied orbits. | Pending submission |

</details>

## Formalizations of known theorems

Some of these proofs differ from the published arguments. Each folder explains the approach.

<details>
<summary>Graphs, set systems, subset sums and cube partitions</summary>

| Folder | Result | Palomar ID |
| --- | --- | --- |
| [alspach-cycle-decomposition](alspach-cycle-decomposition/) | For n odd, K_n decomposes into cycles of any lengths m₁, …, m_t with 3 ≤ mᵢ ≤ n summing to n(n − 1)/2; for n even, K_n minus a perfect matching does so for lengths summing to n(n − 2)/2 (Alspach’s problem, proved by Bryant, Horsley and Pettersson) | [PALOMAR-2026-12-18-000072](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000072&version=1) |
| [baranyai-general](baranyai-general/) | Baranyai’s theorem with prescribed class sizes: for any sizes summing to C(n, k), the k-subsets of an n-set split into classes of those sizes in which, for n > 0, every vertex has degree ⌊k aᵢ/n⌋ or ⌈k aᵢ/n⌉ | [PALOMAR-2026-12-08-000034](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000034&version=1) |
| [forbidden-subset-sums](forbidden-subset-sums/) | Along n ≡ 6 (mod 12), F(⌊2n/3⌋, n)/n → 1/4 (Matijasevick’s Problem 9.1, q = 4): an unconditional formalization of the proof by Song et al. | [PALOMAR-2026-12-07-000061](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000061&version=1) |
| [fractional-looms](fractional-looms/) | Sekletsov disproved both fractional loom conjectures. A different rank-eight construction gives exact fractional minima of 15/2 on both sides and their union, with exact formulas for all positive powers | Pending submission |
| [frucht-cubic](frucht-cubic/) | Every finite group is isomorphic to the automorphism group of a finite connected 3-regular simple graph (Frucht 1949, cubic form) | [PALOMAR-2026-12-09-000010](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-09-000010&version=1) |
| [gkwsingletons](gkwsingletons/) | For partitions of the binary d-cube into edges and squares, allowing singletons increases the natural log of the count by asymptotically 2√(√3−1) · 2^(d−1)/√d (Guo–Kuang–Wang Problem 8.2, sharp constant previously derived by Agent 100) | Pending submission |
| [rotation-distance](rotation-distance/) | For n ≥ 11, the largest rotation distance between two binary trees with n internal nodes is 2n − 6 (Sleator–Tarjan–Thurston, Pournin) | [PALOMAR-2026-12-05-000058](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000058&version=1) |

</details>

<details>
<summary>Elliptic operators</summary>

| Folder | Result | Palomar ID |
| --- | --- | --- |
| [kato-square-root](kato-square-root/) | Auscher, Hofmann, Lacey, McIntosh and Tchamitchian’s Kato square root theorem on ℝⁿ. The square root has domain H¹ and its L² norm is equivalent to the gradient norm. | Pending submission |

</details>

## Reading a proof

Each folder is a self-contained Lake project based on [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate).
For example, start with the [matching problem](erdos-matching-three/README.md), compare the [formal statement](erdos-matching-three/Challenge.lean) with the [informal proof](erdos-matching-three/informal-proof.md), then read the formal proof in [Solution.lean](erdos-matching-three/Solution.lean).

AI agents wrote the formalizations under human direction. Each project's README and `formalization.yaml` credit original work and adaptations. Each project also includes a Comparator configuration.

The tables track submissions to the [Palomar registry](https://palomar-registry.org/) through its [submission form](https://submit.palomar-registry.org/). “Pending submission” means the proof has been checked locally and awaits submission to Palomar.

[Apache-2.0 licence](LICENSE)
