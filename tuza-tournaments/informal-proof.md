# Covering versus packing of transitive triangles in tournaments

Research note, 2026-12-06.

## Abstract

We prove that in every tournament the transitive triangles can be covered by at most twice as many arcs as the
largest set of arc-disjoint transitive triangles: τ_TT(T) ≤ 2ν_TT(T). This is the tournament case of Tuza's
Problem 32, which asks the same for every oriented graph; the oriented-graph case stays open. A balanced bipartition
gives a cover with ⌊(n−1)²/4⌋ arcs, so it is enough to show that every tournament on n ≥ 4 vertices has
g(n) := ⌈⌊(n−1)²/4⌋/2⌉ arc-disjoint transitive triangles. We prove this packing bound at every order by averaging
over relabellings of explicit triangle designs: Steiner triple systems and K_n − K_5 decompositions for odd orders,
and group-divisible designs of type 12^t s^1 with fixed fillers for even orders. The averaging is anchored at one
vertex, and the resulting margins are rational functions certified positive by exact coefficient checks. Fifteen
orders up to 52 use their own explicit designs. The whole argument is checked in Lean 4.

## 1. Definitions and statement

A *tournament* on V, |V| = n, has exactly one arc between any two distinct vertices. A *transitive triangle* (TT3)
is a triple a, b, c with arcs ab, bc, ac; a 3-set that is not transitive is *cyclic*. A *packing* is a set of TT3s,
no two sharing an arc; a *cover* is a set of arcs meeting every TT3. ν_TT(T) and τ_TT(T) are the largest packing and
the smallest cover. Write d⁺(v) for the out-degree (score), t(T) for the number of TT3s and c(T) = C(n,3) − t(T).

**Theorem.** For every tournament T, τ_TT(T) ≤ 2ν_TT(T).

**Theorem P.** For every n ≥ 4, every tournament on n vertices has at least g(n) = ⌈⌊(n−1)²/4⌋/2⌉ arc-disjoint TT3s.

P fails at n = 3 (the directed 3-cycle has ν = 0 < g(3) = 1), but there τ = 0 as well.

**P implies the Theorem.** Split V into parts of sizes ⌊n/2⌋ and ⌈n/2⌉ and keep the arcs inside the parts. Any three
vertices have two in one part, so this is a cover, of size C(⌊n/2⌋,2) + C(⌈n/2⌉,2) = ⌊(n−1)²/4⌋ ≤ 2g(n). For n ≤ 3,
⌊(n−1)²/4⌋ ≤ 1, so one TT3 (or the empty cover, if there is none) suffices.

## 2. Tools

**Score identity.** Every TT3 has a unique source, so t(T) = Σ_v C(d⁺(v),2) = [nμ(μ−1) + Σ_v (d⁺(v) − μ)²]/2 with
μ = (n−1)/2. Balancing the integer scores gives t(T) ≥ t_min(n), where t_min(n) = n(n−1)(n−3)/8 for odd n and
n(n−2)²/8 for even n. At odd n, each vertex with score ≠ μ adds at least 1/2 more.

**Theorem A (averaging).** Let B_1, …, B_r be subsets of the labels [n], pairwise sharing at most one label. Some
are triangles; each other block B_i carries a proved bound m_i ≤ ν(T') for every tournament T' on |B_i| vertices.
For a uniformly random bijection σ from labels to V, the union of packings inside the σ(B_i) is a packing, and a
triangle block's image is a uniform 3-set, transitive with probability t(T)/C(n,3). Hence
ν(T) ≥ ⌈Σ m_i + #triangles · t(T)/C(n,3)⌉: some σ reaches the mean, and ν is an integer.

**Anchored averaging.** Fix a vertex x with out-neighbourhood O (|O| = a) and in-neighbourhood I (|I| = b). Average
only over bijections that send a fixed label to x, a fixed set of a labels onto O and the rest onto I. A block then
maps to a uniform 3-set with the same profile (how many vertices in {x}, O, I). Two kinds of block are special:
- {x, p, p'} with p, p' on the same side is always transitive (x is its source or sink);
- a block avoiding x with i labels on the O side is transitive with probability f_i = 1 − y_i/N_i, where
  N_i = C(a,i)C(b,3−i) and y_i counts the cyclic 3-sets of T − x with i vertices in O (types with N_i = 0 have no
  blocks and are omitted).

Reversing every arc keeps TT3s, cyclic triangles and packings, so we may assume a ≥ b.

**The y_i are controlled by:** Σ_i y_i = c(T − x); 0 ≤ y_i ≤ N_i; y_3 ≤ C(a,3) − t_min(a), y_0 ≤ C(b,3) − t_min(b);
y_2 ≤ b⌊a²/4⌋ and y_1 ≤ a⌊b²/4⌋ (a cyclic triple with two vertices in O and one in I needs one O-vertex on each side
of the I-vertex). The total is bounded in one of two ways:
- *most cycles:* Σ_x c_x = 3c, so a vertex x in the most cyclic triangles has c − c_x ≤ (n−3)c/n, and
  c ≤ C(n,3) − t_min(n);
- *most balanced:* if x has the score closest to (n−1)/2 and a = m + 1 + δ (n = 2m + 2), every other vertex deviates
  at least as much, and t(T − x) ≥ t_min(n−1) + (n−1)δ²/2.

**Lemma B.** If x is a most balanced vertex with 2a ≥ n, then 4a + 2 ≤ 3n. (Each vertex has out- or in-degree at least
a; a vertex of T[H], H = {v : d⁺(v) ≥ a}, has at most (|H|−1)/2 out-neighbours inside H, so |H| ≤ 2n − 1 − 2a; the
same holds for the in-side, and the two sets cover V.) So δ ≤ m/2 and b ≥ m/2.

## 3. Orders 4 to 11

- n = 4: every tournament on four vertices has a TT3 (a check of the 2⁶ orientations).
- n = 5: the scores sum to 10, so some vertex v has even score. The other four vertices split into two pairs, each
  pair on one side of v; the two triangles {v, p, p'} are transitive and share only v.
- n = 6, 7, 8, 9: Theorem A with triangle blocks only (4, 7, 8 and 12 pairwise edge-disjoint triangles; 7 and 9 are
  Steiner triple systems) and t ≥ t_min gives means 12/5, 21/5, 36/7, 54/7, whose ceilings are 3, 5, 6, 8 = g(n).
- n = 10, 11: anchored averaging at a vertex in the most cyclic triangles, with the bound c − c_x ≤ 28 (n = 10) and
  ≤ 40 (n = 11). The design is the matching pairs {x, p, p'} inside O and inside I plus edge-disjoint triangles
  avoiding the matching. There are 13 designs across the 11 cases a = 5, …, 10; at (n, a) = (11, 5) and (11, 7) two
  designs are averaged. The worst bound is 217/18 > 12 at (11, 7) and 19/2 > 9 at n = 10. Only the per-type caps
  0 ≤ y_i ≤ N_i and the total are used: the loss Σ w_i y_i/N_i is at most (max_i w_i/N_i) · Σ y_i.

## 4. Odd orders n ≥ 13

- **n ≡ 1, 3 (mod 6).** A Steiner triple system on n points (Bose's construction for 3 mod 6, Skolem's for 1 mod 6)
  and Theorem A give mean μ²/2 − μ/(2(2μ−1)) with μ = (n−1)/2, which is above g(n) − 1.
- **n ≡ 5 (mod 12).** One K_5 block (ν ≥ 2 by §3) plus a triangle decomposition of K_n − K_5, and t ≥ t_min(n).
  The margin over g(n) − 1 is (n+7)/(4(n−2)).
- **n ≡ 11 (mod 12), n ≥ 59: Lemma Z.** Write n = 12t + 23 = 2μ + 1, t ≥ 3.
  - *No vertex has score μ.* Then t(T) ≥ t_min(n) + n/2, and the K_5 route above gives P(n).
  - *Some vertex x has score μ.* For z ≠ x, let c_z be the number of cyclic triangles {z, o, i} with o ∈ O \ {z}
    and i ∈ I \ {z}. A 3-set has at most two such z, so Σ_{z≠x} c_z ≤ 2c ≤ 2(C(n,3) − t_min(n)), and some z has
    6c_z ≤ (2μ+1)(μ+1). Reverse T if needed so that z → x. In T − z (order n − 1 ≡ 10 mod 12) x has score μ, so x is
    a most balanced vertex with a = μ odd and κ = 2 in the notation of §5; run Lemma D there. In each of the four
    κ = 2 star states, every dipole has one pair on each side. Add {z, r, r'} on each of the 2d = 6t + 6 dipole leave
    edges rr' before averaging; their arcs are used nowhere else. Use one relabelling for the whole design, fixing
    both x and z. Each added block contributes at least 1 − c_z/[μ(μ−1)] to the mean. This adds at least
    (μ+1)/2 = g(n) − g(n−1) to the even-order mean bound once μ³ − 29μ² + 47μ + 5 ≥ 0, which holds for μ ≥ 29, so
    the combined mean exceeds g(n) − 1; round up only then. The star leave edges are not needed.
- **n = 23, 35, 47** are finite cases (§6).

The K_n − K_5 decompositions (n ≡ 5 mod 6): take a 3-GDD of type 6^u on the first 6u points and fill each 6-group
together with the last five points by K_11 − K_5 (each of the five 1-factors of K_6 joined to one of the five
points). The 6^u designs come from the same tools as §5.2; n = 17 is an explicit design.

## 5. Even orders n ≥ 14: Lemma D on the designs F(n)

### 5.1 Lemma D

Labels: x (label 0), u (label 1) and m = (n−2)/2 pairs {2+2i, 3+2i}. The pairs are grouped into clusters: *dipoles*
(two pairs), at most one *tripole* (three pairs) and, when n ≡ 4 (mod 6), one *star* (four pairs). Each cluster has
a fixed leave R (for a dipole on labels b..b+3: the edges (b+1)(b+2) and b(b+3); in the star case R is not a
matching). A *design* B is a triangle decomposition of the edges among labels 1..n−1 other than the pairs, R and
nothing through x, such that every triangle through u has its other two labels in different clusters (the
*u-condition*). The leave and the edge xu are unused.

Take x a most balanced vertex, reversed so that a = d⁺(x) ≥ n/2. A *state* sends ⌊a/2⌋ whole pairs to O (and u to
the side of odd size) at minimum cost, the cost being the number of R-edges with both ends on one side. Put
κ = ⌊a/2⌋ − d (d the number of dipoles). If the chosen special-cluster state puts s₀ pairs on O, send κ − s₀ dipoles
wholly to O and one pair of every other dipole to O. Use the class-specific weighted distribution of states. Averaging over states and side-respecting bijections, every
{x, p, p'} is transitive, so

  ν(T) ≥ ⌈m + Σ_i w_i f_i⌉,

where w_i is the expected number of design triangles with i labels on O. Some single state does at least as well as
the average, and anchored averaging is applied in that state.

**Weak duality.** With ρ = |B|/C(n−1,3) we have Σ_i w_i = ρ Σ_i N_i. Put ε_i = w_i − ρN_i and let U_i bound 1 − f_i
(from the caps in §2). Since Σ_i N_i f_i = t(T − x) ≥ L := t_min(n−1) + (n−1)δ²/2,

  Σ_i w_i f_i ≥ ρL − Σ_{i: ε_i > 0} ε_i U_i.

P(n) follows when m + ρL − Σ_{ε_i>0} ε_i U_i > g(n) − 1. Checking all 16 sign patterns of (ε_0..ε_3) is the same as
checking the positive part.

### 5.2 The designs F(n)

Write n = 12t + s + 2 with s fixed by the class: s = 0, 26, 16, 18, 20, 22 for n ≡ 2, 4, 6, 8, 10, 0 (mod 12). On the
labels 2..n−1 take a 3-GDD of type 12^t s^1. Fill each 12-group together with u by a copy of a fixed 14-point filler
D_14 (three dipoles), and the s-group S together with u by a filler D_{s+2} (D_18, D_20, D_22, D_24, D_28) that
contains the special clusters required by that class. Cross-group edges lie in the GDD, every edge inside a group or from u to it lies in its filler
or its leave, and every u-triangle lies in a filler, so F(n) is a Lemma D design.
When s = 0, D₂ is empty and contributes no triangles.

**Type counts are forced.** Every GDD triangle meets three groups, and each S-label lies in 6t GDD triangles. So the
number of design triangles of each *type* (special pairs met, whether u is met, the multiset of dipoles met) is a
fixed polynomial in t of degree at most 2 for each class. Then w_i is an exact rational function of (t, κ) for each
class and parity e = a mod 2. Lemma B bounds κ, and the certificate covers every integer κ in range.

**The GDDs, with no appeal to existence theorems.**
- *Bose core.* Bose's Steiner triple system on Z_u × Z_3 (u odd) without its vertical blocks is a 3-GDD of type 3^u.
- *Lemma P.* For u ≡ 3 (mod 6), 0 < 2d < u, 3 ∤ d, and c ∈ {0,1,2}, set T(x,d,a) = {(x−d,a), (x+d,a), (x,a+1)} and
  P_{d,c} = {T(x,d,a) : x ∈ ℤ_u, x ≡ c (mod 3), a ∈ ℤ₃}. The P_{d,c} are disjoint parallel classes of the core, at
  least u in all.
- *Lemma W.* For u ≡ 3 (mod 6) and every even h ≤ 8u there is a 3-GDD of type 12^u h^1: inflate the core by 4, replace
  each core triangle by a decomposition of K_{4,4,4} into 16 − 4j triangles and 2j perfect matchings (j = 0..4; I_0 is
  the XOR Latin square), join the q-th matchings along a released parallel class into a perfect matching of all 12u
  points, and cone each matching to its own hole point. Weight 2 (octahedra: 4 − 2j triangles and 2j matchings)
  gives type 6^u h^1 for even h ≤ 4u.
- *Lemma R.* The same construction with the core replaced by a 3-GDD of type 6^t with c disjoint parallel classes,
  inflated by 2, gives 12^t h^1 for every even h ≤ 4c. Fifteen explicit masters (t = 4, 5, 6, 7, 8, 10, 11, 12, 13,
  14, 16, 17, 18, 23, 24; c = 9 for t = 4, otherwise 7) give 12^t s^1 for every even s ≤ 28.
- *Hole trick.* From 12^u (12r+s)^1 and 12^r s^1, fill the hole to get 12^{u+r} s^1.
- *Schedule.* For t ≥ 3 and even s ≤ 28, except (t, s) = (3, 26), (3, 28): Lemma W for t ≡ 3 (mod 6); Lemma R for a
  master size; the hole trick with (u, r) = (15,4), (15,5), (15,7), (21,4), (21,5), (21,7), (21,8) for
  t = 19, 20, 22, 25, 26, 28, 29; and for t ≥ 30, r = 9, 4, 5, 7, 8 for t ≡ 0, 1, 2, 4, 5 (mod 6) with u = t − r ≥ 21,
  where 12r + s ≤ 136 < 8u.

The schedule gives F(n) for every even n from 38, 64, 54, 56, 58, 60 in the classes 2, 4, 6, 8, 10, 0 (mod 12).
Order 64 has no 12^3 26^1 GDD (the 26-point hole needs 26 ≤ 12·2); it uses an explicit design with the same layout
and type counts. The fillers themselves give F(n) at 14, 18, 20, 22, 24, 28, and explicit dipole-only designs give
26, 30, 42.

### 5.3 Margins

For each class, parity and sign pattern, the quantity in §5.1 is a ratio num/den of polynomials in (t, κ) with
integer coefficients. Both are shown positive on the whole range of (t, κ) used: on boxes by the signs of all
coefficients in a Bernstein (homogeneous interval) basis, with bisection, and on half-lines t ≥ t_0 by the signs of
the coefficients after the shift t = t_0 + y. The ranges are t ≥ 1 for class 2 (n ≥ 14), t ≥ 0 for classes 6, 10, 0
(n ≥ 18, 22, 24) and t ≥ 3 for classes 8, 4 (n ≥ 56, 64).

## 6. Finite orders

The remaining orders are 12, 36, 48 (class 0), 16, 28, 40, 52 (class 4), 20, 32, 44 (class 8), 34, 46 (class 10)
and the odd orders 23, 35, 47. In the special classes t = 1, 2 cannot carry a design of the
F(n) shape with the fixed filler; at 20 and 28 the filler is used as the design, but with the finite certificate.

- **Even orders.** Use triangles that avoid x and do not use matching edges, plus one triangle through x on each
  matching edge. Every matching edge lies within one side. At 12 and 16 the matching can vary with the score, and x
  has label n−1.
  At 12 and 16 use score-specific block lists and an anchor in the most cyclic triangles. At the other finite
  even orders use a fixed list and a most balanced anchor. For each feasible score use one side assignment, except
  at the minimum scores of 34 and 40, where two assignments are combined with weights 1 and 3. Apply the loss
  certificate to the four profiles avoiding x; the two same-side anchored profiles contribute their full weight. Let
  W be the sum of the assignment weights (1 for a single assignment, 4 for a 1:3 combination) and w_j the resulting
  weighted block count for profile j. With v, s > 0, s·w_j ≤ λ·N_j for the four profiles avoiding x, and
  v·Σ_j y_j ≤ C, check v·s·W·(g(n)−1) + λ·C < v·s·Σ_j w_j. Thus at least one assignment gives a packing of size at
  least g(n).
- **Odd orders 23, 35, 47.** Let r be the number of vertices of score μ. If r is below a cutoff (17, 23, 29 at n = 23, 35, 47), the K_5
  route with t ≥ t_min(n) + (n − r)/2 suffices. Otherwise take x of score μ in the most cyclic triangles among those
  r. The design on all n labels has the matching triangles at x, triangles through the last label z on edges of the
  leave, and one *mixed* triangle {x, o, i} through x, transitive with probability 1 − c_x/μ². Two mirrored side
  assignments are averaged. The certificate bounds Σ_j y_j + (7/40)c_x using r·c_x ≥ 3c − (n − r)μ² and
  c ≤ C(n,3) − t_min(n) − (n − r)/2.

## 7. What is checked by exact computation in Lean

Lean verifies these exact computations without native code: the four-vertex case uses `decide`; separate verified
checks and `decide +kernel` certify the explicit designs, profiles, type counts and margins. They cover:
- the 2⁶ orientations at n = 4;
- block lists for the following explicit designs, using checks suited to each construction: bit-mask scans for some
  lists, direct incidence and matching checks for the multipartite fillings, and profile or type-count checks where
  used: the GDDs, the
  15 masters and their parallel classes, the fillers D_14..D_28, the designs at 26, 30, 42, 64, the K_{4,4,4} and
  octahedron fillings, K_11 − K_5 and K_17 − K_5;
- the per-class tables of type counts that F(n) produces from its pieces;
- the positivity certificates of §5.3 (a coefficient identity links each margin expression to its certified ratio)
  and the integer certificates of §6.

The general parts (Theorem A, anchored averaging, the score bounds, Lemma B, weak duality, Lemmas P, W, R, the hole
trick, the schedule, Bose, Skolem, and the cover) are ordinary Lean proofs.

## 8. Map to the Lean modules

| Argument | Modules |
|---|---|
| Statement; cover and P ⇒ Theorem | `Challenge.lean`, `Tuza32/Cover.lean` |
| Split by order and class | `Tuza32/Assembly.lean` |
| Theorem A, score identity, t_min | `TheoremA.lean`, `Small.lean` |
| n = 4..9; n = 10, 11 | `Small.lean`, `SmallPacking.lean`; `Anchored.lean`, `AnchoredSmall.lean` |
| STS, Bose core, Lemmas P, W, R, hole trick, checker | `Designs.lean`, `LemmaW.lean`, `HoleR.lean`, `Check.lean`, `Masters.lean`, `Schedule.lean` |
| F(n): layout, gluing, fillers, n = 64 | `DesignSpec.lean`, `FillTD.lean`, `Fill.lean`, `FCheck.lean`, `Witness.lean`, `N64.lean` |
| Lemma D: tournament side, Lemma B, duality | `MarginCore.lean` |
| Lemma D by class (2, 6, 10, 0, 8, 4) | `Margin2/6/10/0/8/4.lean` with `MarginStates`, `States10`, `C0*`, `Margin8*`, `C4*`, `Class6*`, `Adapter2`, `PMod2` |
| Positivity certificates | `CertSound.lean`, `MarginLink.lean`, `CertR*.lean`, `MarginCert*.lean`, `Cert10.lean`, `C4Cert*.lean` |
| Odd orders | `OddBase.lean` (STS), `KN5.lean`, `OddK5.lean`, `Odd11.lean` (Lemma Z), `OddAll.lean`, `OddFinal.lean` |
| Finite orders | `FiniteCore`, `FiniteDesign`, `FiniteCases`, `FiniteScore`, `FiniteMixed`, `FiniteOddScore`, `FiniteOddCases`, `Finite12..52.lean` |

## 9. Remarks

- **Prior work.** The tournament case was known for all large n. Kabiya and Yuster prove that every n-vertex
  tournament has at least (41/300)n²(1 − o(1)) arc-disjoint TT3s; since 41/300 > 1/8, twice this exceeds
  ⌊(n−1)²/4⌋, the balanced-cut cover, for all n past a threshold the paper does not state. Yuster's vector clique
  decompositions (2019) improve the asymptotic constant; again only for large n. Yuster (arXiv:2312.01901,
  Theorem 1.7) proves τ_H(D) ≤ f(H)ν*_H(D) for every arc-weighted directed multigraph D, and Corollary 1.10 gives
  τ_H(D) ≤ f(H)ν_H(D) + o(n²) for n-vertex directed graphs. By his Lemma 3.2, f(H) is at most the largest bipartite
  subgraph of H, which is ⌊k²/4⌋ for a k-vertex tournament. The paper does not name the transitive triangle;
  specialised to H = TT3 (k = 3, f ≤ 2) these give τ_TT ≤ 2ν*_TT and τ_TT ≤ 2ν_TT + o(n²) for all oriented graphs.
  Aharoni and Zerbib (Theorems 2.1 and 2.3, for 3-uniform hypergraphs with pair covers and pair packings) give,
  applied to the triples spanning a TT3 in an oriented graph, τ_TT ≤ (66/23)ν_TT and τ_TT ≤ 2ν*_TT, with strict
  inequality in the fractional bound when a transitive triangle exists.
- **Scope.** The exact statement τ_TT ≤ 2ν_TT for every tournament, at every order, has not appeared to our
  knowledge; literature searches are not a guarantee, and this note makes no claim of priority. It is not a proof of
  Problem 32, which asks for every oriented graph and is open (it contains Tuza's triangle conjecture: orient a
  graph along a vertex order and every triangle becomes transitive). It is not a new asymptotic result.
- No packing minimum on six or more vertices is used anywhere.

## 10. Verification

The paper argument was read by separate AI reviewers, section by section, and its exact computations were rerun
independently. For the branches that differ from the earlier argument (orders 20 and 28, the finite even orders,
orders 23, 35 and 47, and the balanced odd branch), this note follows the Lean proof; the formal verification is the
check of record. No human mathematical review was performed. The Lean formalization is the check of record:
`Tuza32.tuza_tournaments`, no sorry, axioms propext, Classical.choice and Quot.sound only.

## References

- Zs. Tuza, Unsolved Combinatorial Problems, Part I, BRICS Lecture Series LS-01-1 (2001), §9, Problem 32.
  https://www.brics.dk/LS/01/1/BRICS-LS-01-1.pdf
- M. Kabiya, R. Yuster, Packing transitive triples in a tournament, Annals of Combinatorics 12 (2008) 291–306.
  https://doi.org/10.1007/s00026-008-0352-3
- R. Yuster, Vector clique decompositions, Proceedings of the 30th ACM-SIAM Symposium on Discrete Algorithms
  (SODA 2019) 1221–1238. https://arxiv.org/abs/1902.00682
- R. Yuster, Packing and covering a given directed graph in a directed graph, SIAM Journal on Discrete Mathematics 38 (2024)
  43–54, doi:10.1137/22M1534134. https://arxiv.org/abs/2312.01901
- R. Aharoni, S. Zerbib, A generalization of Tuza's conjecture, Journal of Graph Theory 94 (2020) 445–462.
  https://arxiv.org/abs/1611.07497
