module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
open Finset

namespace EF
abbrev PointSet (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (PointSet n)
variable {n r : ℕ}

/-- Every selection of one member per family has at least t common points. -/
def Cross (t : ℕ) (F : Fin r → Family n) : Prop :=
  ∀ X : Fin r → PointSet n, (∀ i, X i ∈ F i) →
    t ≤ (univ.filter fun x => ∀ i, x ∈ X i).card

noncomputable def μ (p : ℝ) (F : Family n) :=
  ∑ X ∈ F, p ^ X.card * (1 - p) ^ (n - X.card)

/-- Formula (4) of Tokushige's author manuscript, with an integer exponent. -/
noncomputable def threshold (b : ℝ) (r : ℕ) :=
  (b ^ (1 - (r : ℤ)) - b) / (1 - b) - r

/-- The upper bound implied by the conjecture immediately after Theorem 4. -/
def UnequalBound : Prop :=
  ∀ r n t : ℕ, 2 ≤ r → 1 ≤ t → t ≤ n →
    ∀ b : ℝ, 0 < b → b < 1 → (r : ℝ) ≥ 1 / (1 - b) →
      (t : ℝ) ≤ threshold b r →
      ∀ (p : Fin r → ℝ), (∀ i, 0 < p i ∧ p i < b) →
        ∀ F : Fin r → Family n, Cross t F →
          (∏ i, μ (p i) (F i)) ≤ ∏ i, (p i) ^ t

theorem unequal_disproof : ¬ UnequalBound := by
  sorry

end EF
