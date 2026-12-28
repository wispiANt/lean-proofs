module

public import Joined.NodePriceLimit

@[expose] public section

open Window
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_tilt_scale (P D Y S : ℝ) (hp : 1 ≤ P) (hd : 1 ≤ D) (hy : 2 ≤ Y)
    (hd' : D ≤ P^(1/100:ℝ)) (hs : P^(99/100:ℝ) ≤ S) (hs' : S ≤ P) :
    let α := 2*Y*D/P^2
    (α*S)^2+(1/S)^2 ≤ ((2*Y)^2+1)*P^(-(196/100):ℝ) ∧
    1+α*S^2 ≤ (1+2*Y)*P^(1/100:ℝ) := by
  intro α
  have hp' : 0 < P := by linarith
  have h : 0 < S := lt_of_lt_of_le (by positivity) hs
  have h₁ : α*S ≤ 2*Y*P^(-(99/100):ℝ) := by
    unfold α
    calc
      _ ≤ 2*Y*P^(1/100:ℝ)/P^2*P := by gcongr
      _ = _ := by
        rw [show -(99/100:ℝ) = 1/100-1 by norm_num,Real.rpow_sub hp',Real.rpow_one]
        field_simp
  have h₂ : 1/S ≤ P^(-(99/100):ℝ) := by
    rw [Real.rpow_neg hp'.le]
    exact one_div_le_one_div_of_le (by positivity) hs |>.trans_eq (one_div _)
  have h₃ : (P^(-(99/100):ℝ))^2 ≤ P^(-(196/100):ℝ) := by
    rw [← Real.rpow_mul_natCast hp'.le]
    exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
  constructor
  · rw [add_mul,one_mul]
    have h₄ := pow_le_pow_left₀ (show 0 ≤ α*S by unfold α; positivity) h₁ 2
    rw [mul_pow (2*Y)] at h₄
    exact add_le_add (h₄.trans (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)))
      ((pow_le_pow_left₀ (by positivity) h₂ 2).trans h₃)
  · rw [add_mul,one_mul]
    apply add_le_add (hd.trans hd')
    unfold α
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    gcongr

end Window.Pairs
