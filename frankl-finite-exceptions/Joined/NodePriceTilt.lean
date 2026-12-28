module

public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_price_tilt (b R : ℕ) (x u : ℝ) (hx : 0 ≤ x) (hu : 0 ≤ u)
    (h : x ≤ b*u) (hs : u ≤ 1) (hr : R*u ≤ 1/2) :
    x ≤ b ∧ Real.exp (x/2) ≤ (2:ℝ)^b ∧
      (b ≤ R → Real.exp x-1 ≤ 2*R*u) := by
  have he (y : ℝ) (hy₀ : 0 ≤ y) (hy : y ≤ 1/2) : Real.exp y ≤ 1+2*y := by
    have ha := Real.add_one_le_exp (-y)
    rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at ha
    apply le_of_mul_le_mul_left _ (show 0 < -y+1 by linarith)
    nlinarith
  have hx' := h.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hs)
  refine ⟨hx',?_,?_⟩
  · rw [show x/2 = x*(1/2) by ring]
    apply (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx' (by norm_num : (0:ℝ) ≤ 1/2))).trans
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [he (1/2) (by norm_num) le_rfl]) _
  · intro hb
    have hl := h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) hu)
    linarith [he x hx (hl.trans hr)]

end Window.Pairs
