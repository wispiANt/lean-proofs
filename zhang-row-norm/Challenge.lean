module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

open Matrix Finset
namespace Zhang113

variable {n : ℕ}

/-- Conjecture 1.13 of Teng Zhang, arXiv:2603.07423v2, p. 8, with squared row norms. -/
theorem conjecture (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (h₁ : ∀ i, 1 ≤ ∑ j, A i j ^ 2)
    (h₂ : ∑ i, 1 / (1 + ∑ j, A i j ^ 2) ≤ 1) :
    ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ i, |x i| ≤ |(A *ᵥ x) i| := by sorry

/-- The same conjecture as printed, with the Euclidean norm of each row. -/
theorem conjecture_norm (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (h₁ : ∀ i, 1 ≤ ‖WithLp.toLp 2 (A i)‖)
    (h₂ : ∑ i, 1 / (1 + ‖WithLp.toLp 2 (A i)‖ ^ 2) ≤ 1) :
    ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ i, |x i| ≤ |(A *ᵥ x) i| := by sorry

/-- The exact criterion. The two row conditions cannot be weakened for any list of
positive squared row norms. -/
theorem criterion (hn : 2 ≤ n) (R : Fin n → ℝ) (hR : ∀ i, 0 < R i) :
    (∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ i, ∑ j, A i j ^ 2 = R i) →
      ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ i, |x i| ≤ |(A *ᵥ x) i|) ↔
    (∀ i, 1 ≤ R i) ∧ ∑ i, 1 / (1 + R i) ≤ 1 := by sorry

end Zhang113
