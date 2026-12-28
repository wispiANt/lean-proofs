module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem artificial_node_charges (b q H M h m : ℝ) (hq : 1 ≤ q) (hb : q ≤ b)
    (hH : 0 ≤ H) (hM : 0 ≤ M) (hh : 2 ≤ h) (hh' : h ≤ 3) (hm : 0 ≤ m)
    (hc : b^2*m ≤ q^3*H) :
    m/b ≤ H*(q/b) ∧
    ((92/3 : ℝ)*((2*b*M)^(h-1)*m)^(2/h))/b ≤
      ((92/3 : ℝ)*((2*M)^(h-1)*(q^3*H))^(2/h)/q)*(q/b) := by
  have hq' : 0 < q := by linarith
  have hb' : 0 < b := by linarith
  have hh₀ : 0 < h := by linarith
  constructor
  · rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hb'.le
    apply le_of_mul_le_mul_left _ (by positivity : 0 < q^2)
    refine le_trans (b := b^2*m) (by gcongr) ?_
    exact hc.trans_eq (by ring)
  · rw [← mul_div_assoc,div_mul_cancel₀ _ hq'.ne']
    apply div_le_div_of_nonneg_right _ hb'.le
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    rw [mul_right_comm (2:ℝ) b M,Real.mul_rpow (by positivity) hb'.le,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have he : b^(h-1) ≤ b^2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (hq.trans hb) (by linarith : h-1 ≤ (2:ℝ))
    exact (mul_le_mul_of_nonneg_right he hm).trans hc

end Window.Pairs
