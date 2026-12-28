module

public import Joined.NodeOuterCharge

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_geometric_sum (L : ℕ) (S : ℝ) (hS : 0 < S) :
    (∑ i ∈ Ioc (-(L:ℤ)) L, Real.exp (-|(i:ℝ)|/S)) ≤ 2*S+1 := by
  suffices (∑ i ∈ Ioc (-(L:ℤ)) L, Real.exp (-|(i:ℝ)|/S)) ≤
      (2*S+1)*(1-Real.exp (-(L:ℝ)/S)) from this.trans (by
        nlinarith [mul_nonneg hS.le (Real.exp_pos (-(L:ℝ)/S)).le,Real.exp_pos (-(L:ℝ)/S)])
  induction L with
  | zero => simp
  | succ L ih =>
    have he : Ioc (-(↑(L+1:ℕ):ℤ)) (↑(L+1:ℕ):ℤ) =
        insert ((L:ℤ)+1) (insert (-(L:ℤ)) (Ioc (-(L:ℤ)) L)) := by
      ext x; simp; omega
    rw [he,sum_insert (by simp),sum_insert (by simp)]
    push_cast
    rw [abs_neg,abs_of_pos (by positivity : 0 < (L:ℝ)+1),abs_of_nonneg (Nat.cast_nonneg L)]
    have hh : (1/S+1)*Real.exp (-((L:ℝ)+1)/S) ≤ Real.exp (-(L:ℝ)/S) := by
      refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1/S))
        (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add];congr 1;ring
    have hh' := mul_le_mul_of_nonneg_left hh hS.le
    rw [← mul_assoc,mul_add,mul_one,mul_one_div_cancel hS.ne'] at hh'
    linarith

end Window.Pairs
