module
public import AsymmetricCovering.ReservedVariance
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common exclusion table is allowed across shifts. -/
public section
namespace AsymmetricCovering
open Finset

theorem sum_shifts {Ω I : Type} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (A : Finset I) (X : Ω → I → ℝ) (d L : ℝ)
    (hv : ∀ i ∈ A, ∑ x, p x * (X x i - d)^2 ≤ L) :
    ∑ x, p x * ((∑ i ∈ A, X x i) - A.card * d)^2 ≤ (A.card:ℝ)^2 * L := by
  have h (x : Ω) : ((∑ i ∈ A, X x i) - A.card * d)^2 ≤
      A.card * ∑ i ∈ A, (X x i - d)^2 := by
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sum_sub_distrib] using
      sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (fun i => X x i - d)
  calc
    _ ≤ ∑ x, (A.card:ℝ) * ∑ i ∈ A, p x * (X x i - d)^2 := by
      refine sum_le_sum fun x _ => ?_
      rw [← mul_sum,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h x) (hp x)
    _ ≤ _ := by
      rw [← mul_sum,sum_comm,sq,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hv

end AsymmetricCovering
