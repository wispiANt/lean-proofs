module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped ContDiff

namespace Window.Pairs
noncomputable section

/-- A common bound for the lower jets of each factor gives the
binomial product bound at the next order. -/
theorem product_jet_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (n : ℕ) (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (x : E) (C D : ℝ) (hC : 0 ≤ C)
    (h₁ : ∀ j ≤ n, ‖iteratedFDeriv ℝ j f x‖ ≤ C)
    (h₂ : ∀ j ≤ n, ‖iteratedFDeriv ℝ j g x‖ ≤ D) :
    ‖iteratedFDeriv ℝ n (fun x => f x * g x) x‖ ≤ (2 : ℝ)^n * C * D := by
  refine (norm_iteratedFDeriv_mul_le hf hg x le_rfl).trans ?_
  calc
    _ ≤ ∑ j ∈ range (n+1), (n.choose j : ℝ) * (C*D) := by
      apply sum_le_sum
      intro j hj
      have hn := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (h₁ j hn) (h₂ (n-j) (Nat.sub_le ..)) (norm_nonneg _) hC) (by positivity)
    _ = _ := by
      rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_two]
      ring

end
end Window.Pairs
