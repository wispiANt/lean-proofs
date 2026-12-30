module

public import Spanning.Conflict

@[expose] public section
namespace Spanning

/-- The distinguished vertex still has both kinds of neighbor after any k deletions. -/
def Mark {n : Nat} (T : Digraph n) (k : Nat) (z : Fin n) : Prop :=
  ∀ r : List (Fin n), r.length ≤ k → (∃ i, i ∉ r ∧ T i z) ∧ (∃ j, j ∉ r ∧ T z j)

/-- Every vertex except the possible common forced neighbor supports an alternating path. -/
def CompatibleOff {n : Nat} (D : Digraph n) (x y : Fin n) (E : Fin n → Prop) : Prop :=
  ∀ z, z ≠ x → z ≠ y → ¬ E z → (D x z ∧ D z y) ∨ (D y z ∧ D z x)

end Spanning
