module

public import Joined.NodeStripPower

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_outer_absorb (d i A P C S b s V : ℝ)
    (hA : 0 ≤ A) (hP : 0 < P) (hS : 0 < S) (hs : 0 ≤ s)
    (hV : s*V ≤ b/4) (hgap : C/P^2+1/S^2 ≤ s*b/4)
    (hd : d ≤ A/P*Real.exp (C*(i/P)^2)) :
    d*Real.exp ((s*i)^2*V - s*(b*i^2/2)) ≤ A/P*Real.exp 1*Real.exp (-|i|/S) := by
  refine (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,mul_assoc (A/P) (Real.exp 1),← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have ha : |i|/S ≤ (i/S)^2+1 := by
    rw [← abs_of_pos hS,← abs_div,abs_of_pos hS]
    nlinarith [sq_abs (i/S),sq_nonneg (|i/S|-1)]
  have h := mul_le_mul_of_nonneg_right hgap (sq_nonneg i)
  have g := mul_le_mul_of_nonneg_left hV (mul_nonneg hs (sq_nonneg i))
  rw [neg_div,div_pow]
  rw [div_pow] at ha
  simp only [div_eq_mul_inv] at h g ha ⊢
  linarith only [h,g,ha]

end Window.Pairs
