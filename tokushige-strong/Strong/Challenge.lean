module

public import EF.Challenge
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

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
