module

public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_geometric_price (b : ℕ) : (b:ℝ)^3 ≤ 8*(2:ℝ)^b := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    by_cases h : b < 4
    · interval_cases b <;> norm_num
    rw [pow_succ (2:ℝ) b,Nat.cast_succ]
    have hb : 4 ≤ (b:ℝ) := by exact_mod_cast le_of_not_gt h
    have ht : ((b:ℝ)+1)^3 ≤ (5/4*b)^3 := by gcongr;linarith
    rw [mul_pow] at ht
    linarith [show 0 ≤ (2:ℝ)^b by positivity]

end Window.Pairs
