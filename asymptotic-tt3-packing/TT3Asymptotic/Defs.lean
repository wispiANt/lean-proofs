module

public import Mathlib

@[expose] public section

/-!
# Definitions

Word for word the definitions of `Challenge.lean`.
-/

namespace TT3Asymptotic

open Finset

variable {n : ℕ}

/-- `adj` is a tournament on `Fin n`. -/
def IsTournament (adj : Fin n → Fin n → Prop) : Prop :=
  (∀ u, ¬ adj u u) ∧ ∀ u v, u ≠ v → (adj u v ↔ ¬ adj v u)

/-- The ordered triple `(a, b, c)` spans a transitive triple: `a → b`, `b → c`, `a → c`. -/
def TT (adj : Fin n → Fin n → Prop) (t : Fin n × Fin n × Fin n) : Prop :=
  adj t.1 t.2.1 ∧ adj t.2.1 t.2.2 ∧ adj t.1 t.2.2

/-- The three arcs of the ordered triple `(a, b, c)`. -/
def arcs (t : Fin n × Fin n × Fin n) : Finset (Fin n × Fin n) :=
  {(t.1, t.2.1), (t.2.1, t.2.2), (t.1, t.2.2)}

/-- A set of pairwise arc-disjoint transitive triples. -/
def IsTT3Packing (adj : Fin n → Fin n → Prop) (P : Finset (Fin n × Fin n × Fin n)) : Prop :=
  (∀ t ∈ P, TT adj t) ∧ (P : Set (Fin n × Fin n × Fin n)).PairwiseDisjoint arcs

end TT3Asymptotic
