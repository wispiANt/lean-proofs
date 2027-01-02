module

public import Std

@[expose] public section

namespace Green24

abbrev Copy := Int × Int

def Valid (A : List Int) (p : Copy) : Prop :=
  p.2 ≠ 0 ∧ p.1 ∈ A ∧ p.1 + p.2 ∈ A ∧ p.1 + 3*p.2 ∈ A

/-- A duplicate-free exhaustive enumeration of the signed copies. -/
def Counts (A : List Int) (m : Nat) : Prop :=
  ∃ L : List Copy, L.Nodup ∧ L.length = m ∧ ∀ p, p ∈ L ↔ Valid A p

def target (n : Nat) := n*n/3 + 1 - n + (if n = 7 then 1 else 0)

def Maximum (n m : Nat) : Prop :=
  (∀ A : List Int, A.Nodup → A.length = n → ∀ k, Counts A k → k ≤ m) ∧
  ∃ A : List Int, A.Nodup ∧ A.length = n ∧ Counts A m

/-- Green's Problem 24 for nonconstant affine images, counting both orientations. -/
theorem exact_maximum (n : Nat) (hn : 1 ≤ n) : Maximum n (target n) := by
  sorry

end Green24
