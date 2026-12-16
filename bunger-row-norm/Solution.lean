module

public import Bunger
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

open Matrix Finset
namespace Bunger

variable {n : ℕ}

/-- Bünger's conjecture, with the Euclidean row norm written out. -/
theorem conjecture_two (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n)
    (h : ∀ i, Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt (∑ j, A i j ^ 2)) :
    ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ i, |(A *ᵥ x) i| ≥ |x i| := by
  exact row_norm A hn fun i ↦ (Real.sqrt_le_sqrt_iff
    (sum_nonneg fun j _ ↦ sq_nonneg (A i j))).mp (h i)

/-- Exact obstruction to strict expansion under the original row bound. -/
theorem strict_failure (A : Matrix (Fin n) (Fin n) ℝ) (hn : 3 ≤ n)
    (h : ∀ i, Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt (∑ j, A i j ^ 2)) :
    (¬ ∃ x : Fin n → ℝ, ∀ i, |(A *ᵥ x) i| > |x i|) ↔
      ∃ (r c : Fin n → ℝ) (e : Equiv.Perm (Fin n)),
        (∀ i, |r i| = 1) ∧ (∀ i, |c i| = 1) ∧
        ∀ i j, r i * A i j * c j =
          (if e i < e j then 1 else if e i = e j then 0 else -1) := by
  exact rigidity A hn fun i ↦ (Real.sqrt_le_sqrt_iff
    (sum_nonneg fun j _ ↦ sq_nonneg (A i j))).mp (h i)

end Bunger
