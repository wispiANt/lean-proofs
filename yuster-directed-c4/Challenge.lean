module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-! At `k = 4`, Yuster's Conjecture 1.5 (R. Yuster, *Packing and covering a given directed graph
in a directed graph*, arXiv 2312.01901) asserts `τ₄(D) ≤ 2 ν₄(D)` for all sufficiently large orders.
`Statement` uses the equivalent all-orders formulation by isolated-vertex padding. It assumes no
loops, allows opposite arcs, and represents adjacency by a relation, so parallel arcs cannot occur.
`Solution.lean` proves `¬ YusterC4.Statement`. -/

namespace YusterC4

open Finset

variable {V : Type*}

/-- `a → b → c → d → a` is a directed 4-cycle on four distinct vertices. -/
def IsC4 (D : Digraph V) (a b c d : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  D.Adj a b ∧ D.Adj b c ∧ D.Adj c d ∧ D.Adj d a

/-- The arc set of the cycle `a → b → c → d → a` (its four rotations have the same arc set). -/
def c4Arcs [DecidableEq V] (a b c d : V) : Finset (V × V) := {(a, b), (b, c), (c, d), (d, a)}

/-- `S` meets every directed 4-cycle in at least one arc. -/
def IsCover (D : Digraph V) (S : Finset (V × V)) : Prop :=
  ∀ a b c d, IsC4 D a b c d → (a, b) ∈ S ∨ (b, c) ∈ S ∨ (c, d) ∈ S ∨ (d, a) ∈ S

/-- `P` is a family of arc sets of directed 4-cycles, pairwise arc-disjoint. -/
def IsPacking [DecidableEq V] (D : Digraph V) (P : Finset (Finset (V × V))) : Prop :=
  (∀ C ∈ P, ∃ a b c d, IsC4 D a b c d ∧ C = c4Arcs a b c d) ∧ (P : Set (Finset (V × V))).PairwiseDisjoint id

/-- `τ₄`: the minimum size of a set meeting every directed 4-cycle. On a finite vertex type, the
set of all ordered pairs is a cover. -/
noncomputable def tau4 (D : Digraph V) : ℕ := sInf {k | ∃ S, IsCover D S ∧ S.card = k}

/-- `ν₄`: the most pairwise arc-disjoint directed 4-cycles. -/
noncomputable def nu4 [Fintype V] [DecidableEq V] (D : Digraph V) : ℕ := by
  classical exact ((univ : Finset (Finset (Finset (V × V)))).filter (IsPacking D)).sup card

/-- Yuster's Conjecture 1.5 at `k = 4`, for every finite loopless digraph. ("For all `n`
sufficiently large" is no weaker: adding isolated vertices changes neither `τ₄` nor `ν₄`.) -/
def Statement : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V),
  (∀ v, ¬ D.Adj v v) → tau4 D ≤ 2 * nu4 D

/-- Yuster's Conjecture 1.5 fails at `k = 4`. -/
theorem disproof : ¬ Statement := by
  sorry

end YusterC4
