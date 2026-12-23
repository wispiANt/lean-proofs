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

/-- Every secant of A misses the closed convex hull of B. -/
def Misses (A B : Finset Point) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ q ∈ convexHull ℝ (B : Set Point), area a b q ≠ 0

def Split (S A B : Finset Point) : Prop :=
  A ∪ B = S ∧ Disjoint A B ∧ A.card ≤ B.card + 1 ∧ B.card ≤ A.card + 1 ∧
    Misses A B ∧ Misses B A

def Nested (S : Finset Point) : Prop :=
  ∃ A B U V W Z, Split S A B ∧ Split A U V ∧ Split B W Z

/-- The two color classes partition the drawing. -/
theorem avoiding86 :
    ∃ R B : Finset Point, Disjoint R B ∧ R.card = 43 ∧ B.card = 43 ∧
      GeneralPosition (R ∪ B) ∧ ¬ HasHole R B := by
  sorry

/-- This does not assume or conclude that a forcing threshold exists. -/
theorem threshold_lower_bound (N : ℕ)
    (forces : ∀ R B : Finset Point, Disjoint R B → GeneralPosition (R ∪ B) →
      N ≤ (R ∪ B).card → HasHole R B) : 87 ≤ N := by
  sorry

/-- Attainment within the class of two balanced mutually avoiding splits. -/
theorem balanced86 :
    ∃ R B : Finset Point, Disjoint R B ∧ R.card = 43 ∧ B.card = 43 ∧
      GeneralPosition (R ∪ B) ∧ ¬ HasHole R B ∧ Nested (R ∪ B) := by
  sorry

/-- Only drawings in this class are asserted to have size at most 86. -/
theorem upper86 (R B : Finset Point) (disj : Disjoint R B)
    (gp : GeneralPosition (R ∪ B)) (nested : Nested (R ∪ B)) (avoid : ¬ HasHole R B) :
    (R ∪ B).card ≤ 86 := by
  sorry

end FourHoles
