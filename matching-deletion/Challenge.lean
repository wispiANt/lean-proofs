/-
The definitions between the "vendored" markers are copied verbatim from google-deepmind/formal-papers
(Apache License 2.0), commit 6fbdced1be1cb1154052f19f5ca64052e32dc819:
`PaperLib/Combinatorics/Hypergraph/Defs.lean` (`induce`),
`PaperLib/Combinatorics/Hypergraph/Transversal.lean` (`IsMatching`, `matchingNum`) and
`PaperLib/Combinatorics/Hypergraph/PartiteMatching.lean` (`deleteVertices`, `IsPartite`,
`WeakLovaszMatchingConjectureFor`).
-/
module

public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Conjecture 4.3 of Clow, Haxell and Mohar fails in every rank at least three

A. Clow, P. Haxell, B. Mohar, arXiv:2505.05339v2, Conjecture 4.3 (p. 13):

> For every r-partite r-uniform hypergraph H there exists some k with 1 ≤ k ≤ r − 1 such that H
> contains k(r − 1) vertices whose deletion reduces the matching number by at least k.

`Hypergraph.WeakLovaszMatchingConjectureFor r` is the assertion for one rank `r` and all finite `H`
with at least one edge. (Without an edge the assertion fails trivially, so this is the charitable
reading.)
-/

namespace Hypergraph

variable {V : Type*}

/-! ### Vendored definitions (verbatim) -/

/-- The *vertex-induced subhypergraph* `H.induce X` on `X : Set V`, with vertex set `V(H) ∩ X` and
hyperedges `{e ∈ E(H) | e ⊆ X}`. -/
def induce (H : Hypergraph V) (X : Set V) : Hypergraph V where
  vertexSet := V(H) ∩ X
  edgeSet := {e ∈ E(H) | e ⊆ X}
  subset_vertexSet_of_mem_edgeSet' _ he :=
    Set.subset_inter (H.subset_vertexSet_of_mem_edgeSet he.1) he.2

/-- Vertex deletion `H.deleteVertices S` removes the vertex subset `S` from `H`, defined as the
vertex-induced subhypergraph `H.induce Sᶜ`. -/
def deleteVertices (H : Hypergraph V) (S : Set V) : Hypergraph V := H.induce Sᶜ

/-- A hyperedge family `M : Set (Set V)` is a *matching* of `H` if `M ⊆ E(H)` and distinct members
of `M` are disjoint. -/
def IsMatching (H : Hypergraph V) (M : Set (Set V)) : Prop :=
  M ⊆ E(H) ∧ M.Pairwise Disjoint

/-- The *extended matching number* `ν(H) : ℕ∞`: the supremum of `M.encard` over all matchings `M`
of `H`. -/
noncomputable def matchingNum (H : Hypergraph V) : ℕ∞ :=
  sSup (Set.encard '' {M : Set (Set V) | H.IsMatching M})

/-- A hypergraph `H` is *`r`-partite* (`r`-uniform `r`-partite) if `V(H)` admits a partition into
`r` pairwise disjoint parts `P 0, …, P (r - 1)` such that every hyperedge `e ∈ E(H)` meets each
part `P i` in a unique vertex. -/
def IsPartite (H : Hypergraph V) (r : ℕ) : Prop :=
  ∃ P : Fin r → Set V,
    Pairwise (Function.onFun Disjoint P) ∧ (⋃ i, P i) = V(H) ∧
      ∀ e ∈ E(H), ∀ i : Fin r, ∃! v ∈ e, v ∈ P i

/-- **Weak Lovász Matching Conjecture for uniformity `r`**: in every nonempty finite `r`-partite
`r`-uniform hypergraph `H`, there exist `1 ≤ k ≤ r - 1` and `S ⊆ V(H)` of size `k * (r - 1)`
such that deleting `S` decreases `ν(H)` by at least `k`. -/
def WeakLovaszMatchingConjectureFor (r : ℕ) : Prop :=
  ∀ (n : ℕ) (H : Hypergraph (Fin n)),
    H.IsPartite r → E(H).Nonempty →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ r - 1 ∧
        ∃ S : Set (Fin n), S ⊆ V(H) ∧ S.encard = ((k * (r - 1) : ℕ) : ℕ∞) ∧
          (H.deleteVertices S).matchingNum + k ≤ H.matchingNum

/-! ### End of vendored definitions -/

/-- The sizes of the vertex sets whose deletion reduces the matching number by at least `k`. The
least element is the cost `D(k)`. -/
def deletionSizes (H : Hypergraph V) (k : ℕ) : Set ℕ∞ :=
  {d | ∃ S ⊆ V(H), S.encard = d ∧ (H.deleteVertices S).matchingNum + k ≤ H.matchingNum}

/-- Sizes of vertex covers, with the same convention as deletionSizes. -/
def coverSizes (H : Hypergraph V) : Set ℕ∞ :=
  {d | ∃ S ⊆ V(H), S.encard = d ∧ ∀ e ∈ E(H), ∃ v ∈ e, v ∈ S}

/-- In each rank a single witness defeats all k from 1 to r-1. -/
theorem not_weakLovaszMatchingConjectureFor_of_three_le {r : ℕ} (hr : 3 ≤ r) :
    ¬ WeakLovaszMatchingConjectureFor r := by
  sorry

/-- One hypergraph realizes the entire sharp profile, including the cost of
destroying every edge. The last summand in the size condition is ceil(C/(r-1)). -/
theorem exists_deletion_profile {r C n : ℕ} (hr : 3 ≤ r) (hc : 1 ≤ C)
    (hn : r * (C-1) + 1 + C + (C + (r-1) - 1) / (r-1) - 1 ≤ n) :
    ∃ H : Hypergraph (Fin (r*n)), V(H) = Set.univ ∧ H.IsPartite r ∧ E(H).Nonempty ∧
      H.matchingNum = ↑(n-C) ∧ IsLeast H.coverSizes (↑n : ℕ∞) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ n-C →
        IsLeast (H.deletionSizes k) (↑(min (r*k) (C+k)) : ℕ∞) := by
  sorry

/-- Conjecture 4.3 of Clow, Haxell and Mohar is false for `r = 3`. -/
theorem not_weakLovaszMatchingConjectureFor_three : ¬ WeakLovaszMatchingConjectureFor 3 := by
  sorry

/-- A tripartite 3-uniform hypergraph on 33 vertices with matching number 8 in which reducing the
matching number by one costs exactly 3 vertices and reducing it by two costs exactly 5. The
conjecture would need cost at most 2 or at most 4 respectively. -/
theorem exists_deletion_costs_three_five :
    ∃ H : Hypergraph (Fin 33), V(H) = Set.univ ∧ H.IsPartite 3 ∧ H.matchingNum = 8 ∧
      IsLeast (H.deletionSizes 1) 3 ∧ IsLeast (H.deletionSizes 2) 5 := by
  sorry

end Hypergraph
