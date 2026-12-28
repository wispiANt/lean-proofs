module

public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_price_tail (b d : ℕ) (C P T : ℝ)
    (hb : 1 ≤ b) (hd : 1 ≤ d) (hC : 0 < C) (hp : 1 ≤ P)
    (ht : 8*C^2*b*Real.log P ≤ T) :
    let X := Real.exp (Real.log P/d)
    Real.exp (-T/(2*C^2)) ≤ ((1/X^2)^2)^b ∧ Real.exp (-T/(2*C^2)) ≤ 1/P^4 := by
  intro X
  have hh : -T/(2*C^2) ≤ -(4*(b:ℝ)*Real.log P) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hl := Real.log_nonneg hp
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  constructor
  · unfold X
    rw [← Real.exp_nat_mul,one_div,← Real.exp_neg,← Real.exp_nat_mul,
      ← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    have hu := div_le_self hl hd'
    linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) b)]
  · rw [one_div,← Real.exp_log (show 0 < P^4 by positivity),Real.log_pow,← Real.exp_neg,Real.exp_le_exp]
    push_cast
    nlinarith

end Window.Pairs
