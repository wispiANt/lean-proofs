module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic
public import Joined.PairDefinitions

@[expose] public section

open scoped BigOperators
open Finset
namespace Window.Pairs
theorem trial_loss_scale {Ω : Type*} (A : Finset Ω) (ha : A.Nonempty)
    (V loss : Ω → ℝ) (v e C J P : ℝ)
    (hv : 0 ≤ v) (hve : v/P ≤ 2*e) (he : 0 ≤ e) (hP : 1 ≤ P) (hJ : 0 ≤ J)
    (hl : ∀ x ∈ A, 0 ≤ loss x ∧ loss x ≤ C/P * V x)
    (hvar : (𝔼 x ∈ A, (V x-v)^2) ≤ J*e^2) :
    (𝔼 x ∈ A, loss x ^ 2) ≤ C^2 * (2*J+8)*e^2 := by
  have hp : 0 < P := by linarith
  have hb (x : Ω) (hx : x ∈ A) :
      loss x ^ 2 ≤ C^2 * (2*(V x-v)^2 + 2*(2*e)^2) := by
    refine (pow_le_pow_left₀ (hl x hx).1 (hl x hx).2 2).trans ?_
    rw [show C/P * V x = C*(V x/P) by ring,mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h₁ := pow_le_pow_left₀ (div_nonneg hv hp.le) hve 2
    have h₂ : ((V x-v)/P)^2 ≤ (V x-v)^2 := by
      rw [div_pow]
      exact div_le_self (sq_nonneg _) (one_le_pow₀ hP)
    rw [show V x/P = (V x-v)/P + v/P by ring]
    nlinarith only [h₁,h₂,sq_nonneg ((V x-v)/P-v/P)]
  refine (expect_le_expect hb).trans ?_
  rw [← mul_expect,expect_add_distrib,← mul_expect,expect_const ha]
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left hvar (by norm_num : (0:ℝ) ≤ 2)) _) (sq_nonneg C)) ?_
  exact le_of_eq (by ring)

end Window.Pairs
