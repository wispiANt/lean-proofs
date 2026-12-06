module

public import Mathlib

@[expose] public section

/-!
# Tuza's conjecture for transitive triangles in tournaments

Tuza's Problem 32 asks whether, in every tournament, the transitive triangles (copies of TT3) can be
covered by at most twice as many arcs as the largest number of arc-disjoint transitive triangles:
`τ_TT(T) ≤ 2 ν_TT(T)`. The theorem below proves this for every tournament on `n` vertices, every `n`.

Encoding. A tournament on `Fin n` is an irreflexive relation `adj` (`adj u v` means the arc
`u → v`) with exactly one arc between any two distinct vertices. A transitive triangle is
indexed by its ordered vertex triple `(a, b, c)` (source, middle, sink) with arcs
`a → b`, `b → c`, `a → c`; in a tournament this ordering is unique. Arcs are recorded as
unordered pairs `Sym2 (Fin n)`: in a tournament a non-diagonal pair names exactly one arc.
A packing is a set of transitive triangles no two sharing an arc; a cover is a set of arcs
meeting every transitive triangle. The theorem returns a cover and a packing with
`|C| ≤ 2 |P|`, which gives `τ_TT(T) ≤ |C| ≤ 2 |P| ≤ 2 ν_TT(T)` without defining the extrema.
-/

open Finset
open scoped Classical

noncomputable section

namespace Tuza32

variable {n : ℕ}

/-- The ordered triple `(a, b, c)` spans a transitive triangle: `a → b`, `b → c`, `a → c`. -/
def TT (adj : Fin n → Fin n → Prop) (t : Fin n × Fin n × Fin n) : Prop :=
  adj t.1 t.2.1 ∧ adj t.2.1 t.2.2 ∧ adj t.1 t.2.2

/-- A tournament on `Fin n`: irreflexive, and exactly one arc between distinct vertices. -/
structure IsTournament (adj : Fin n → Fin n → Prop) : Prop where
  irrefl : ∀ u, ¬ adj u u
  tour : ∀ u v, u ≠ v → (adj u v ↔ ¬ adj v u)

/-- The three (unordered) arcs of a triple. -/
def arcs (t : Fin n × Fin n × Fin n) : Finset (Sym2 (Fin n)) :=
  {s(t.1, t.2.1), s(t.2.1, t.2.2), s(t.1, t.2.2)}

/-- An arc-disjoint packing of transitive triangles. -/
def IsPacking (adj : Fin n → Fin n → Prop) (P : Finset (Fin n × Fin n × Fin n)) : Prop :=
  (∀ t ∈ P, TT adj t) ∧
    (P : Set (Fin n × Fin n × Fin n)).Pairwise fun t u => Disjoint (arcs t) (arcs u)

/-- A set of genuine arcs (non-diagonal pairs) meeting every transitive triangle. -/
def IsCover (adj : Fin n → Fin n → Prop) (C : Finset (Sym2 (Fin n))) : Prop :=
  (∀ e ∈ C, ¬ e.IsDiag) ∧ ∀ t, TT adj t → ∃ e ∈ arcs t, e ∈ C

/-- **Tuza's conjecture for tournaments**: the transitive triangles of every tournament can be
covered by at most twice as many arcs as an arc-disjoint packing of transitive triangles has
members, so `τ_TT(T) ≤ 2 ν_TT(T)`. -/
theorem tuza_tournaments (n : ℕ) (adj : Fin n → Fin n → Prop) (hT : IsTournament adj) :
    ∃ (C : Finset (Sym2 (Fin n))) (P : Finset (Fin n × Fin n × Fin n)),
      IsCover adj C ∧ IsPacking adj P ∧ C.card ≤ 2 * P.card := by
  sorry

end Tuza32
