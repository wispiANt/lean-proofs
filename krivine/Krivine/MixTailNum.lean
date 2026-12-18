module
public import Krivine.MixTailGeom

@[expose] public section
namespace Krivine.Mix
open Finset

set_option maxHeartbeats 1000000 in
lemma R_bounds : 22/25 < Real.arsinh 1 ∧ Real.arsinh 1 < 441/500 := by
  constructor
  · rw [← Real.exp_lt_exp, Real.exp_arsinh]
    have h := Real.exp_bound' (x := 22/25) (by norm_num) (by norm_num) (n := 8) (by decide)
    have hl : (1414:ℝ)/1000 < Real.sqrt (1 + 1^2) := Real.lt_sqrt_of_sq_lt (by norm_num)
    norm_num [sum_range_succ, Nat.factorial] at h
    linarith
  · rw [← Real.exp_lt_exp, Real.exp_arsinh]
    have h := Real.exp_bound (x := 441/500) (by norm_num) (n := 8) (by decide)
    have hu : Real.sqrt (1 + 1^2) < (1415:ℝ)/1000 := by
      rw [Real.sqrt_lt (by norm_num) (by norm_num)]
      norm_num
    have hlo := (abs_le.mp h).1
    norm_num [sum_range_succ, Nat.factorial] at hlo
    linarith

lemma R_nonneg : 0 ≤ Real.arsinh 1 := by linarith [R_bounds.1]

lemma R_cubic : (11:ℝ)/100 ≤ Real.arsinh 1 ^ 3 / 6 := by
  have he := pow_le_pow_left₀ (by norm_num) R_bounds.1.le 3
  linarith

set_option maxHeartbeats 2000000 in
lemma L_cost : ∑ j ∈ range 18, L (2+j) < 26/1000 := by
  norm_num [L, Cert.denom, sum_range_succ]

end Krivine.Mix
