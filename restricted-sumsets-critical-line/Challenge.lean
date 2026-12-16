module

public import Mathlib

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open Finset
open scoped Pointwise
namespace Dow

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

structure Admissible (A B : Finset G) (R : Finset (G × G)) (r : ℕ) : Prop where
  sub : R ⊆ A ×ˢ B
  row : ∀ x ∈ A, #(B.filter fun y => (x,y) ∈ R) ≤ r
  col : ∀ y ∈ B, #(A.filter fun x => (x,y) ∈ R) ≤ r

def restricted (A B : Finset G) (R : Finset (G × G)) : Finset G :=
  ((A ×ˢ B) \ R).image (fun xy => xy.1 + xy.2)

/-- The matching correction uses the ceiling of the binary logarithm. -/
noncomputable def cutoff (r p : ℕ) : ℝ :=
  (if r = 1 then Real.logb 2 p + Real.logb 2 ⌈Real.logb 2 p⌉₊ / 2
   else ((4*r-1 : ℕ) : ℝ) * Real.logb 2 p) + (10^12*(r+1)^2 + 8*r^2 + 8200 : ℕ)

def losses (p r h : ℕ) [NeZero p] : Set ℤ :=
  {z | ∃ (A B : Finset (ZMod p)) (R : Finset (ZMod p × ZMod p)),
    A.Nonempty ∧ B.Nonempty ∧ #A + #B = p-h ∧ Admissible A B R r ∧
      z = (#A : ℤ) + #B - 1 - #(restricted A B R)}

def exactLoss (n r : ℕ) : ℤ :=
  if n ≤ 2*r then (n : ℤ)-1 else if n = 2*r+1 then (2:ℤ)*r-1 else 2*r

/-- For each fixed positive degree the maximum has logarithmic order.
The lower bound is attained as an inequality already at total size p. -/
theorem critical_order {r : ℕ} (hr : 0 < r) :
    ∃ P : ℕ, ∀ p ≥ P, ∀ [Fact p.Prime],
      (∀ (A B : Finset (ZMod p)) (R : Finset (ZMod p × ZMod p)),
        A.Nonempty → B.Nonempty → p ≤ #A + #B → Admissible A B R r →
        (#(restricted A B R)ᶜ : ℝ) ≤ (269 * r / Real.log 2) * Real.log p) ∧
      (∃ (A B : Finset (ZMod p)) (R : Finset (ZMod p × ZMod p)),
        A.Nonempty ∧ B.Nonempty ∧ #A + #B = p ∧ Admissible A B R r ∧
        (r / (2 * Real.log 18)) * Real.log p ≤ (#(restricted A B R)ᶜ : ℝ)) := by
  sorry

/-- Question 4.2 at or above the explicit cutoff. No monotonicity assumption. -/
theorem question42_exact {r : ℕ} (hr : 0 < r) :
    ∃ P : ℕ, ∀ p ≥ P, ∀ [Fact p.Prime], ∀ h : ℕ, h + 2 ≤ p → cutoff r p ≤ h →
      IsGreatest (losses p r h) (exactLoss (p-h) r) := by
  sorry

end Dow
