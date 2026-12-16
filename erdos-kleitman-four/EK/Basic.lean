module

public import Mathlib.Tactic

@[expose] public section


open Finset
namespace EK

abbrev Point (k : ℕ) := Fin (4*k+1)
abbrev Family (k : ℕ) := Finset (Finset (Point k))

variable {k : ℕ}

/-- Members must be distinct, so the empty set can occur once. -/
def NoFour (F : Family k) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ D ∈ F,
    A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D →
    Disjoint A B → Disjoint A C → Disjoint A D →
    Disjoint B C → Disjoint B D → Disjoint C D → False

def marked (k : ℕ) (M : Finset (Point k)) : Family k :=
  univ.powerset.filter fun S => k+1 ≤ S.card + (S ∩ M).card

def exceptional (T : Finset (Point 1)) : Family 1 :=
  univ.powerset.filter fun S =>
    (2 ≤ S.card ∨ (S.card = 1 ∧ S ⊆ T)) ∧ S ≠ univ \ T

def target (k : ℕ) : ℕ :=
  (∑ j ∈ Icc (k+1) (4*k+1), (4*k+1).choose j) +
    ((4*k+1).choose k - (4*k+1-2).choose k) +
    (if 3 ≤ k then (4*k+1-2).choose (k-3) else 0)

end EK
