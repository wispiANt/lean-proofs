module

public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_merger_power (h M B D A q : ℝ) (hh : 2 < h) (hu : h < 256/127)
    (hm : 1 ≤ M) (hb : 1 ≤ B) (hd : 0 ≤ D) (ha : D ≤ A*B) (hq : 0 < q) :
    ((2*M)^(h-1)*(q^3*D))^(2/h) ≤ (2*M)^(3/2:ℝ)*(1+q^3*A)*B := by
  have h₀ : 1 ≤ 2*M := by linarith
  have hs : 0 < h := by linarith
  have hx : 0 ≤ (2*M)^(h-1)*(q^3*D) := by positivity
  have hy : 2/h ≤ (1:ℝ) := (div_le_iff₀ hs).mpr (by linarith)
  have h₁ : 1 ≤ (2*M)^(3/2:ℝ) := Real.one_le_rpow h₀ (by norm_num)
  have h₂ := Real.rpow_le_rpow_of_exponent_le h₀ (show h-1 ≤ (3/2:ℝ) by linarith)
  have h₃ : 0 ≤ q^3*A*B := by
    rw [mul_assoc]
    exact mul_nonneg (by positivity) (hd.trans ha)
  rw [mul_assoc ((2*M)^(3/2:ℝ)),add_mul,one_mul]
  rcases le_total ((2*M)^(h-1)*(q^3*D)) 1 with hle|hle
  · apply (Real.rpow_le_one hx hle (by positivity : 0 ≤ 2/h)).trans
    exact one_le_mul_of_one_le_of_one_le h₁ (by linarith)
  · apply (Real.rpow_le_rpow_of_exponent_le hle hy).trans
    rw [Real.rpow_one]
    exact mul_le_mul h₂ (by linarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ q^3 by positivity)])
      (by positivity) (by positivity)

end Window.Pairs
