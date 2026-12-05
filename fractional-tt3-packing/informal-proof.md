# Fractional packings of transitive triples in tournaments

Research note, 2026-11-30; revised 2026-12-05.

## Abstract

We prove that every tournament on n vertices has a fractional packing of transitive triples of total weight at
least ⌈n(n−3)/6⌉. Combined with the cyclic three-part construction of Kabiya and Yuster (*Packing transitive triples in a
tournament*, Section 2.4), this gives the minimum of the fractional transitive-triple packing number over
n-vertex tournaments, for every n. The proof
is the triangle-removal proof of Turán's theorem, applied to the weighted dual. By the Nutov–Yuster theorem the
integral and fractional packing numbers differ by o(n²), so every n-vertex tournament has n²/6 − o(n²) arc-disjoint
transitive triples. This proves Yuster's 2004 conjecture on transitive triples in its asymptotic form. The best refereed asymptotic lower
bound we found is ν(n) ≥ (85/588)n² − o(n²), implied by Theorem 4 of Yuster (2019), where ν(n) is the minimum integral packing number over
n-vertex tournaments. Schubr's unrefereed December 2026 preprint claims ν(n) ≥ cn² − o(n²) with c ≈ 0.1478. The exact integral conjecture, ν(T) ≥ ⌈n(n−3)/6⌉ (Open Problem Garden;
Yuster 2004), is not settled here.

## 1. Definitions and statement

A *tournament* T on vertex set V, |V| = n, is a loopless orientation of the complete graph: for every two distinct
u, v, exactly one of the arcs uv and vu is present. A *transitive triple* (TT3) consists of three distinct vertices
a, b, c with arcs ab, bc, ac. A *triangle* is any 3-vertex set. It is either
transitive (it spans a TT3) or cyclic (ab, bc, ca).

A *fractional TT3-packing* is a weight φ(t) ≥ 0 on each TT3 t such that, for every arc e, the TT3s containing e
have total weight at most 1. The fractional packing number ν*(T) is the largest possible total weight. The integral
packing number ν(T) is the same maximum with φ restricted to {0, 1}, so ν(T) ≤ ν*(T).

**Theorem.** For every tournament T on n vertices, ν*(T) ≥ ⌈n(n−3)/6⌉ = C(n,2) − ⌊n²/3⌋.

**Corollary (exact value).** min over n-vertex tournaments T of ν*(T) = ⌈n(n−3)/6⌉.

*Upper bound for the corollary (Kabiya–Yuster, Section 2.4, using the construction of Yuster 2004, Section 4).* Split V into V1, V2, V3 as equally as possible. Orient
every arc from V1 to V2, from V2 to V3 and from V3 to V1, and orient arcs inside each part arbitrarily. A triangle
with one vertex in each part is cyclic. So every TT3 contains an arc inside a part. Every fractional packing
therefore has weight at most the number of such arcs, which is C(n,2) − ⌊n²/3⌋ (the arcs not in the Turán graph
T₃(n)).

**Corollary (asymptotic).** By Nutov–Yuster (Theorem 1.2: ν ≥ ν* − o(n²) for packings of a fixed family into
n-vertex oriented graphs; Kabiya–Yuster, Corollaries 2.2–2.3, for transitive tournaments), every n-vertex tournament
has n²/6 − o(n²) arc-disjoint transitive triples. Counting arcs gives at most n(n−1)/6, so the constant 1/6 is sharp.

## 2. Proof

### 2.1 Passing to the dual and capping

By LP duality, ν*(T) = τ*(T). Here τ*(T) is the minimum of Σ_e y_e over y ≥ 0 such that y(t) := Σ_{e∈t} y_e ≥ 1
for every TT3 t. Both programs are feasible (φ = 0; y ≡ 1) and bounded, so strong duality holds.

If y is feasible, so is min(y, 1) taken coordinatewise. If some arc of t has y_e ≥ 1, then t keeps weight ≥ 1;
otherwise nothing changes on t. Capping never increases Σ y, so some optimal y has 0 ≤ y ≤ 1.

Substitute x = 1 − y. Then x ∈ [0,1]^E, and y(t) ≥ 1 is equivalent to x(t) ≤ 2. Hence

  τ*(T) = C(n,2) − X(T),  where X(T) = max { Σ_e x_e : x ∈ [0,1]^E, x(t) ≤ 2 for every TT3 t }.

Cyclic triangles carry no constraint. The theorem is therefore equivalent to

  **(★)  X(T) ≤ ⌊n²/3⌋ for every tournament T on n vertices.**

For x ∈ {0,1}^E, the support of x contains no TT3 and is therefore K₄-free, since every 4-vertex tournament
contains a TT3; Turán's theorem then gives (★) in this binary case. (★) extends that bound to fractional weights.

### 2.2 The local lemma

**Fact (4-vertex tournaments).** A 4-vertex tournament has at most 2 cyclic triangles. The score sequences
(3,2,1,0), (3,1,1,1), (2,2,2,0) and (2,2,1,1) give 0, 1, 1 and 2 cyclic triangles respectively, using
#cyclic = C(4,3) − Σ_v C(d⁺(v), 2).

**Lemma.** Let x be feasible for X(T), and let S = {a, b, c} be a triangle of maximum weight s := x(S) among all
triangles, cyclic or transitive. For every vertex w ∉ S, let D(w) = x_{wa} + x_{wb} + x_{wc}, the arcs between w and
S in either direction. Then D(w) ≤ 2.

*Proof.* The three triangles wab, wbc and wca have total weight 2·D(w) + s, since each arc at w lies in two of them
and each arc of S in one. By maximality each has weight ≤ s, and a transitive one also has weight ≤ 2.

- *S cyclic and s ≥ 2.* By the Fact, at most one of wab, wbc, wca is cyclic, and the other two are TT3s. So
  2D(w) + s ≤ s + 2 + 2, hence D(w) ≤ 2. (If none is cyclic the total is ≤ 6 ≤ s + 4.)
- *S transitive.* Then s ≤ 2. If s = 2, each w-triangle has weight ≤ 2, so 2D(w) + 2 ≤ 6 and D(w) ≤ 2.
- *s < 2 (S of either kind).* Every triangle has weight ≤ s, so 2D(w) + s ≤ 3s and D(w) ≤ s < 2.

The cases are exhaustive, because a transitive triangle has weight ≤ 2. ∎

The lemma needs only feasibility of x, not optimality.

### 2.3 Induction

Let B(S) be the total x-weight of arcs with at least one end in S. By the lemma and s ≤ 3,

  B(S) = s + Σ_{w∉S} D(w) ≤ 3 + 2(n − 3) = 2n − 3.

The restriction of x to T − S is feasible for X(T − S), because every TT3 of T − S is a TT3 of T. So, for an optimal x,

  X(T) = B(S) + Σ_{e ⊂ V∖S} x_e ≤ 2n − 3 + X(T − S).

Induct on n in steps of 3.
- *Bases* n = 0, 1, 2: X(T) ≤ C(n,2) = 0, 0, 1 = ⌊n²/3⌋.
- *Step, for n ≥ 3:* X(T) ≤ 2n − 3 + ⌊(n−3)²/3⌋ = ⌊n²/3⌋. This holds because n² − (n − 3)² = 3(2n − 3), so
  n²/3 and (n−3)²/3 differ by the integer 2n − 3 and their floors differ by the same amount.

This proves (★).

### 2.4 Rounding

C(n,2) − ⌊n²/3⌋ = ⌈n(n−1)/2 − n²/3⌉ = ⌈n(n−3)/6⌉. This is checked for every n mod 6. Therefore
ν*(T) = τ*(T) = C(n,2) − X(T) ≥ ⌈n(n−3)/6⌉. ∎

## 3. Verification

**AI review.** A separate AI reviewer checked duality and capping, the case split, the 4-vertex counts, the floor
identity for each n mod 3 and the ceiling identity for each n mod 6. No human mathematical review was performed.
The Lean formalization (Section 4) is the check of record.

## 4. Formalisation (Lean 4 / Mathlib)

The proof is in `FracTT3/Basic.lean`; it uses only the axioms propext, Classical.choice and Quot.sound, and no sorry.
The weighted Turán bound is `FracTT3.frac_turan`:

    theorem frac_turan (adj : Fin n → Fin n → Prop) (x : Fin n → Fin n → ℝ)
        (hirr : ∀ u, ¬ adj u u)
        (htour : ∀ u v, u ≠ v → (adj u v ↔ ¬ adj v u))
        (hsym : ∀ u v, x u v = x v u)
        (hnn : ∀ u v, u ≠ v → 0 ≤ x u v)
        (hle : ∀ u v, u ≠ v → x u v ≤ 1)
        (htr : ∀ a b c, adj a b → adj b c → adj a c → x a b + x b c + x a c ≤ 2) :
        ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v), x u v ≤ ((n ^ 2 / 3 : ℕ) : ℝ)

This is (★) with the floor ⌊n²/3⌋ (natural-number division), proved by the induction of Section 2.3 with the max-weight
triangle (`Finset.exists_max_image` over `powersetCard 3`) and the 4-vertex fact.

`FracTT3.frac_packing` is the fractional theorem with total C(n,2) − ⌊n²/3⌋:

    theorem frac_packing (adj : Fin n → Fin n → Prop)
        (hirr : ∀ u, ¬ adj u u)
        (htour : ∀ u v, u ≠ v → (adj u v ↔ ¬ adj v u)) :
        ∃ phi : Fin n × Fin n × Fin n → ℝ,
          (∀ t, 0 ≤ phi t) ∧ (∀ t, ¬ TT adj t → phi t = 0) ∧
          (∀ u v, adj u v → ∑ t, phi t * arcInd t (u, v) ≤ 1) ∧
          (n : ℝ) * (n - 1) / 2 - ((n ^ 2 / 3 : ℕ) : ℝ) ≤ ∑ t, phi t

Here `TT adj (a, b, c)` means a→b, b→c, a→c, and `arcInd t p` counts how often the ordered pair p is one of the three
arcs of t. The duality step is proved directly from `geometric_hahn_banach_point_closed`, by separating the target point
from the image of a compact box. The rounding is formalised too: the induction in `main` carries
⌊|s|²/3⌋, and `FracTT3.frac_packing_ceil` states the packing total ≥ ⌈n(n−3)/6⌉. This is the theorem `Solution.lean` uses for
`FracTT3.fractional_tt3_packing`. The fractional theorem is fully machine-checked.

## 5. Remarks

- The integral conjecture ν(T) ≥ ⌈n(n−3)/6⌉ remains open; the weighted triangle-removal argument does not by
  itself give an integral packing.
- Earlier asymptotic lower bounds ν(n) ≥ c n² − o(n²) that we found: c = 41/300 (Kabiya–Yuster 2008); c = 85/588,
  implied by Theorem 4 of Yuster's vector clique decompositions (2019). An unrefereed
  preprint claims c ≈ 0.1478 by flag algebras (Schubr, 2026).
- Small cases were known: Yuster (2004) verified the integral conjecture for n ≤ 8, which gives the fractional
  bound there since ν ≤ ν*; Kabiya–Yuster (2008, Section 3) determined ν₃*(10) = 12; and Yuster (2019, Section 3.1,
  Lemma 3.1 and Table 1) showed by computer that every tournament on n = 10, …, 14 vertices has a fractional triangle
  decomposition whose transitive triples carry weight at least 12, 15, 18, 22 and 26 respectively, which gives the
  fractional bound for those n.
  We found no earlier proof of the formula for every n, or of the asymptotic consequence, but novelty is not
  established: literature searches are not a guarantee, and this note makes no claim of priority.

## References

- M. Kabiya, R. Yuster, Packing transitive triples in a tournament. https://math.haifa.ac.il/raphy/papers/tt3.pdf
  Annals of Combinatorics 12 (2008) 291–306.
- R. Yuster, The number of edge-disjoint transitive triples in a tournament, Discrete Math. 287 (2004) 187–191.
  https://arxiv.org/abs/math/0304180
- Z. Nutov, R. Yuster, Packing directed cycles efficiently, Discrete Applied Mathematics 155(2) (2007) 82–91
  (the integral–fractional packing theorem for fixed families of orientations; Theorem 2.1 in Kabiya–Yuster).
- R. Yuster, Vector clique decompositions, SODA 2019. https://arxiv.org/abs/1902.00682
- S. Schubr, Packing transitive triples in tournaments: a flag-algebra lower bound, unrefereed preprint (2026).
  https://doi.org/10.5281/zenodo.24782082
- P. Turán, On an extremal problem in graph theory (1941).
- Open Problem Garden, Minimum number of arc-disjoint transitive subtournaments of order 3 in a tournament.
  https://openproblemgarden.org/op/minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament
