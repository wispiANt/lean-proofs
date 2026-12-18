module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

section
/-! Independent statements. These propositions assert no results. -/
open Finset
namespace EF
abbrev PointSet (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (PointSet n)
variable {n r : ℕ}

def Cross (t : ℕ) (F : Fin r → Family n) : Prop :=
  ∀ X : Fin r → PointSet n, (∀ i, X i ∈ F i) →
    t ≤ (univ.filter fun x => ∀ i, x ∈ X i).card

def omissions (C : PointSet n) (a : ℕ) : Family n :=
  univ.filter fun X => (C \ X).card ≤ a

noncomputable section
def μ (p : ℝ) (F : Family n) := ∑ X ∈ F, p^X.card * (1-p)^(n-X.card)
def odds (p : ℝ) := (1-p)/p
end
end EF
end

section
open EF Finset
namespace Tokushige

noncomputable def p₀ (t : ℕ) : ℝ := 2 / (Real.sqrt (4 * (t : ℝ) + 9) - 1)

def Triple : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∀ p : ℝ, 0 < p → p ≤ p₀ t →
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, t ≤ n → ∀ F : Fin 3 → Family n,
      Cross t F → (p^t)^3 - δ < ∏ i, μ p (F i) →
      (∃ C : PointSet n, C.card = t ∧ ∀ i, F i ⊆ omissions C 0) ∨
      (p = p₀ t ∧ ∃ C : PointSet n, C.card = t+3 ∧ ∀ i, F i ⊆ omissions C 1)

def Stability : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∀ p : ℝ, 0 < p → p ≤ p₀ t →
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, t ≤ n → ∀ A : Family n,
      Cross t (fun _ : Fin 3 => A) → p^t - ε < μ p A →
      (∃ C : PointSet n, C.card = t ∧ A ⊆ omissions C 0) ∨
      (p = p₀ t ∧ ∃ C : PointSet n, C.card = t+3 ∧ A ⊆ omissions C 1)

def Strict : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∀ p : ℝ, 0 < p → p < p₀ t →
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, t ≤ n → ∀ A : Family n,
      Cross t (fun _ : Fin 3 => A) → p^t - ε < μ p A →
      ∃ C : PointSet n, C.card = t ∧ A ⊆ omissions C 0
end Tokushige
end

namespace Tokushige

theorem triple : Triple := by sorry
theorem stability : Stability := by sorry
theorem strict : Strict := by sorry

end Tokushige
