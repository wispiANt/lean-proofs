# Fractional triangle decompositions of tournaments

Research note, 2026-12-06.

## Abstract

Every tournament on n ≥ 3 vertices has a fractional triangle decomposition with transitive
weight at least n(n−3)/6. The proof removes a lightest triple in the linear programming
dual. The bound is sharp when 3 divides n and for the regular tournament on five vertices.
By Yuster's theorem on vector clique decompositions, this proves his Conjecture 1: on
triangle-divisible orders, full triangle decompositions can be chosen with o(n²) cyclic
triangles. The fractional bound is formalized; this transfer is not.

## 1. Definitions and statement

A *tournament* orients every pair of distinct vertices in exactly one direction. A
*triangle* is any three-element vertex set. It is *transitive* if its arcs are a→b,
b→c and a→c for some ordering of the vertices. Otherwise it is cyclic.

A *fractional triangle decomposition* assigns each triangle t a weight w(t) ≥ 0. For
each arc e, the weights of the triangles containing e sum to exactly 1. Let D*(T) be
the maximum possible total weight of the transitive triangles.

**Theorem.** For every tournament T on n ≥ 3 vertices, D*(T) ≥ f(n) = n(n−3)/6.
Summing the arc loads counts every triangle three times, so the total weight is
C(n,2)/3. Thus the bound is equivalent to cyclic weight at most n/3.

**Background.** Yuster asks for the integral asymptotic conclusion in Conjecture 1
of *Vector clique decompositions* (Section 3.1). Yuster's Table 1 reports the lowest optimal
transitive weights found in its search. Together with Lemma 3.1, these give lower bounds of 12, 15,
18, 22 and 26 for all tournaments of orders 10, 11, 12, 13 and 14, respectively.

## 2. Proof

### 2.1 Passing to the dual

The primal program maximizes the total transitive weight subject to the arc loads
being exactly 1. It is feasible: put 1/(n−2) on every triangle. It is bounded because
each weight is at most 1. By strong LP duality, D*(T) is the minimum total arc weight
Σₑ yₑ subject to the following constraints:

- Each transitive triangle has weight at least 1.
- Each cyclic triangle has weight at least 0.

Here the weight of a triangle is the sum of its three arc weights. The dual arc
weights yₑ are unrestricted in sign because the primal arc loads are equalities.

### 2.2 The local lemma

**Fact.** A 4-vertex tournament has at most two cyclic triangles. The number of
transitive triangles is Σᵥ C(d⁺(v),2), since each has a unique source. The
outdegrees sum to 6, so this sum is smallest for degrees 2, 2, 1, 1, where it is 2.
Balancing any two degrees that differ by at least two can only decrease the sum.

Choose a triangle S of minimum dual weight m. Then m ≥ 0. For v outside S, let d
be the total weight of the three arcs between v and S. The three triangles through
v and a pair of vertices in S have combined weight 2d + m. Each arc to v is counted
twice and each arc of S once.

- If m ≥ 1, each of the three weights is at least m. Thus 2d + m ≥ 3m, so d ≥ 1.
- If m < 1, S is cyclic. By the fact above, at least two of the other triangles
  are transitive. The third has weight at least m by minimality, so
  2d + m ≥ 1 + 1 + m and again d ≥ 1.

### 2.3 Induction

For n ≥ 6, delete S. The removed weight is at least m + (n−3) ≥ n−3. The
remaining arc weights are dual feasible for the smaller tournament, since all
its constraints already held. By induction the total is at least
f(n−3) + (n−3) = f(n).

For n = 3, 4, 5, use the uniform primal weights 1/(n−2). The outdegree count
above and the same balancing argument give at least 0, 2 and 5 transitive
triangles, respectively. The transitive weights are therefore at least
0, 1 and 5/3, each at least f(n). This starts the induction in all three
residue classes. ∎

## 3. Verification

**AI review.** A separate AI reviewer checked the duality, minimum-triple argument,
base cases and transfer to Conjecture 1. No human mathematical review was performed.
An exact LP census of all isomorphism
classes at n = 3 through 9 agreed with the bound and the five-vertex exception.
The Lean formalization (Section 4) is the check of record for the fractional bound.

## 4. Formalisation (Lean 4 / Mathlib)

The proof is in `FracDec/Basic.lean`; it uses only the axioms propext,
Classical.choice and Quot.sound, and no sorry. `Challenge.lean` states the result:

```lean
theorem fractional_decomposition (hn : 3 ≤ n) (adj : Fin n → Fin n → Prop)
    (hirr : ∀ u, ¬ adj u u)
    (htour : ∀ u v, u ≠ v → (adj u v ↔ ¬ adj v u)) :
    ∃ w : Finset (Fin n) → ℝ,
      (∀ s, 0 ≤ w s) ∧ (∀ s, s.card ≠ 3 → w s = 0) ∧
      (∀ u v, u ≠ v → ∑ s ∈ Finset.univ.filter (fun s => u ∈ s ∧ v ∈ s), w s = 1) ∧
      (n : ℝ) * (n - 3) / 6 ≤ ∑ s ∈ Finset.univ.filter (fun s => IsTT adj s), w s
```

Here `IsTT` means the set is the vertex set of a transitive triple. The pair-load
equalities encode arc loads, since each pair of distinct vertices has exactly one arc.

`FracDec.dual_bound` proves the lightest-triple induction with an arbitrary
nonnegative threshold for transitive triples. Its small cases are proved directly
in the dual rather than by the uniform primal weights. `FracDec.frac_decomposition`
uses `geometric_hahn_banach_point_closed` to separate the target pair loads and
transitive score from the compact image of a box of nonnegative weights. This gives
the direction of LP duality the proof needs. `Solution.lean` uses it to prove
`FracDec.fractional_decomposition`.

## 5. Remarks

- **Sharpness.** For 3 | n, use the cyclic three-part construction of Yuster (2004,
  Section 4), with three equal parts. A triangle meeting all three parts is cyclic.
  Every transitive triangle therefore uses an internal arc. Each internal arc has
  load 1, so D*(T) ≤ 3 C(n/3,2) = f(n).
- **The five-vertex exception.** On vertices modulo 5, orient each i toward i+1
  and i+2. The outdegree is 2 at every vertex, so there are five transitive triples.
  In any decomposition the total weight is 10/3. The weight meeting a given vertex
  is 2, since each triangle through it uses two of its four incident arcs. The
  weight meeting both vertices of a given pair is 1. Inclusion–exclusion gives
  weight 10/3 − 2 − 2 + 1 = 1/3 on the complementary triple. Thus all weights are
  1/3 and D*(T) = 5/3, below the ceiling 2.
- **Integral consequence.** Score transitive triangles by 1 and cyclic triangles by 0.
  The worst-case optimal fractional score, normalized by C(n,2)/3, is at least
  (n−3)/(n−1) and at most 1. Its limit is 1. Yuster's Theorem 1, part 2 (p. 4;
  tournament case in Section 2.5, proved there by a short sketch following the graph
  case), equates the integral and fractional limits.
  On orders n ≡ 1 or 3 (mod 6), this yields full decompositions with o(n²) cyclic
  triangles and proves Conjecture 1. It does not give an integral n/3 bound.
- **Relation to packing.** [Fractional TT3 packing](../fractional-tt3-packing/)
  requires only load at most 1 on each arc. Discarding the cyclic triangles from
  a full decomposition gives such a packing. The result here strengthens the
  unrounded guarantee by requiring every arc to be covered exactly, but does not
  imply the rounded packing bound.

## References

- R. Yuster, *Vector clique decompositions*, SODA 2019. https://arxiv.org/abs/1902.00682
- R. Yuster, *The number of edge-disjoint transitive triples in a tournament*, Discrete Math. 287 (2004) 187–191. https://arxiv.org/abs/math/0304180
