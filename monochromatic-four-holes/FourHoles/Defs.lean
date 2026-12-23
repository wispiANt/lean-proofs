module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace FourHoles
open scoped Classical

abbrev Point := Fin 2 → ℝ

/-- Signed double area in the real plane. -/
def area (a b c : Point) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- Every three-element subset has a noncollinear ordering. -/
def GeneralPosition (S : Finset Point) : Prop :=
  ∀ T ⊆ S, T.card = 3 → ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, area a b c ≠ 0

/-- Four vertices of one color in convex position, with no other site of
either color in their convex hull. General position rules out edge sites. -/
def HasHole (R B : Finset Point) : Prop :=
  ∃ Q : Finset Point, Q.card = 4 ∧ (Q ⊆ R ∨ Q ⊆ B) ∧
    (∀ p ∈ Q, p ∉ convexHull ℝ ((Q : Set Point) \ {p})) ∧
    (∀ p, p ∈ R ∨ p ∈ B → p ∈ convexHull ℝ (Q : Set Point) → p ∈ Q)

end FourHoles
