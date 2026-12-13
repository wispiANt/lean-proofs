module

public import Mathlib

@[expose] public section

/-!
# Alspach's cycle decomposition problem (Bryant, Horsley and Pettersson, 2014)

D. Bryant, D. Horsley, W. Pettersson, "Cycle decompositions V: Complete graphs into cycles of
arbitrary lengths", Proc. London Math. Soc. 108 (2014), arXiv:1204.3709, Theorem 1.

A cycle is a list of distinct vertices of length at least 3; its edges join consecutive
vertices and the last vertex to the first. A cycle decomposition of `G` is a list of cycles,
each using only edges of `G`, such that every edge of `G` occurs exactly once among all their
edges (so the cycles are pairwise edge-disjoint and cover `G`).
-/

namespace Alspach

open SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- The edges of the closed walk through `l`: `l[i] l[i+1]` and `l[last] l[0]`. -/
def cycleEdges (l : List V) : List (Sym2 V) :=
  (l.zip (l.rotate 1)).map (fun p => s(p.1, p.2))

/-- `l` lists the vertices of a cycle: at least three of them, all distinct. -/
def IsCycleList (l : List V) : Prop :=
  l.Nodup ∧ 3 ≤ l.length

/-- `cs` is a decomposition of `G` into cycles: every listed cycle is a cycle of `G`, and every
edge of `G` lies in exactly one listed cycle. The length of cycle `c` is `c.length`. -/
def IsCycleDecomp (G : SimpleGraph V) (cs : List (List V)) : Prop :=
  (∀ c ∈ cs, IsCycleList c ∧ ∀ e ∈ cycleEdges c, e ∈ G.edgeSet) ∧
  ∀ e ∈ G.edgeSet, (cs.flatMap cycleEdges).count e = 1

/-- Alspach's problem, odd order: `K_n` (n odd) has a decomposition into cycles of lengths
`m_1, ..., m_t` if and only if `3 ≤ m_i ≤ n` for all `i` and `m_1 + ... + m_t = n(n-1)/2`. -/
theorem alspach_odd (n : ℕ) (hn : Odd n) (ms : List ℕ) :
    (∃ cs : List (List (Fin n)),
        IsCycleDecomp (completeGraph (Fin n)) cs ∧ cs.map List.length = ms) ↔
      ((∀ m ∈ ms, 3 ≤ m ∧ m ≤ n) ∧ ms.sum = n * (n - 1) / 2) := by
  sorry

/-! ## Even order -/

/-- Alspach's problem, even order: `K_n` (n even) has a decomposition into a perfect matching
and cycles of lengths `m_1, ..., m_t` if and only if `3 ≤ m_i ≤ n` for all `i` and
`m_1 + ... + m_t = n(n-2)/2`. -/
theorem alspach_even (n : ℕ) (hn : Even n) (ms : List ℕ) :
    (∃ (I : (completeGraph (Fin n)).Subgraph) (_ : I.IsPerfectMatching)
        (cs : List (List (Fin n))),
        IsCycleDecomp (completeGraph (Fin n) \ I.spanningCoe) cs ∧ cs.map List.length = ms) ↔
      ((∀ m ∈ ms, 3 ≤ m ∧ m ≤ n) ∧ ms.sum = n * (n - 2) / 2) := by
  sorry

end Alspach
