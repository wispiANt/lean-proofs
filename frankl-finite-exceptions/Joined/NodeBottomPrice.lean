module

public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_bottom_price (b : ℕ) (hb : 1 ≤ b) (M P s L X : ℝ)
    (hM : 1 ≤ M) (hP : 1 ≤ P) (hX : X ≤ b)
    (hs : 8*(Real.log (4*M*P^4)+2) ≤ s*L^2) :
    4*M*Real.sqrt (Real.exp (-(s*L)*b*L/4))*Real.exp (X/2) ≤ 1/P^4/(2:ℝ)^b := by
  have h₁ : 1 ≤ 4*M*P^4 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hP)
  have h₂ : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have h₃ := Real.log_nonneg h₁
  have h₄ := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) b)
  have h₅ : (2:ℝ)^b ≤ Real.exp b := by
    rw [← mul_one (b:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
  rw [Real.sqrt_eq_rpow,← Real.exp_mul,div_div (1:ℝ) (P^4) (2^b)]
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ 4*M*Real.exp (-(s*L)*b*L/4*(1/2))*Real.exp (X/2)*(P^4*Real.exp b) := by gcongr
    _ = Real.exp (Real.log (4*M*P^4) + (-(s*L)*b*L/4*(1/2)) + X/2 + b) := by
      rw [Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_log (by positivity)]
      ring
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)

end Window.Pairs
