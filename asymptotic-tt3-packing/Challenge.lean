module

public import Mathlib

@[expose] public section

/-!
# Yuster's transitive-triple conjecture, asymptotically

Yuster (*The number of edge-disjoint transitive triples in a tournament*, Conjecture 1.1) asks
whether every `n`-vertex tournament has at least `⌈n(n-1)/6 - n/3⌉` arc-disjoint transitive
triples. The theorem below is the asymptotic form: for every `ε > 0`, every sufficiently large
tournament has at least `n²/6 - ε n²` of them. The exact bound is not claimed.

Encoding, as in the fractional package. A tournament on `Fin n` is an irreflexive relation `adj`
(`adj u v` means the arc `u → v`) with exactly one arc between any two distinct vertices. A
transitive triple is indexed by its ordered vertex triple `(a, b, c)` with arcs `a → b`, `b → c`
and `a → c`; this ordering is unique in a tournament. A packing is a finite set of transitive
triples whose arc sets are pairwise disjoint.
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

/-- **Yuster's conjecture, asymptotic form.** For every `ε > 0` there is `n₀` such that every
tournament on `n ≥ n₀` vertices has at least `n²/6 - ε n²` arc-disjoint transitive triples. -/
theorem asymptotic_tt3_packing (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ adj : Fin n → Fin n → Prop, IsTournament adj →
      ∃ P : Finset (Fin n × Fin n × Fin n), IsTT3Packing adj P ∧
        (n : ℝ) ^ 2 / 6 - ε * (n : ℝ) ^ 2 ≤ (P.card : ℝ) := by
  sorry

end TT3Asymptotic
