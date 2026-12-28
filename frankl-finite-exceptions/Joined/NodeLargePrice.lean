module

public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_large_price (b R : ℕ) (hb : 7*R ≤ b) (P L X U V tilt cost bot : ℝ)
    (hP : 8 ≤ P) (hL : 0 ≤ L) (hLP : L ≤ P^2) (hX : 4 ≤ X) (hr : P ≤ X^R)
    (hu : U ≤ (1/X^2)^2) (hv : V ≤ ((1/X^2)^2)^b) (ht : tilt ≤ (2:ℝ)^b)
    (hc : U ≤ 1/2 → ∀ W G y : ℝ, 0 ≤ W → 0 ≤ G → 0 ≤ y → U ≤ W^2 → V ≤ (W^2)^b →
      tilt ≤ G^b → W*G ≤ y/2 → 8*L*y^b ≤ 1/P^4 → cost ≤ bot+1/P^4/(2:ℝ)^b) :
    cost ≤ bot+1/P^4/(2:ℝ)^b := by
  have hx : 1 ≤ X := by linarith
  have hp : 0 < P := by linarith
  have hs : 4 ≤ X^2 := by nlinarith
  have hu' : 1/X^2 ≤ 1/2 := by gcongr;linarith
  have ht' : U ≤ 1/2 := hu.trans (by nlinarith [show 0 ≤ 1/X^2 by positivity])
  refine hc ht' (1/X^2) 2 (1/X) (by positivity) (by norm_num) (by positivity) hu hv ht ?_ ?_
  · field_simp
    linarith
  · rw [div_pow,one_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    calc
      _ ≤ 8*P^2*1*P^4 := by gcongr
      _ ≤ P^7 := by nlinarith [mul_le_mul_of_nonneg_right hP (show 0 ≤ P^6 by positivity)]
      _ ≤ (X^R)^7 := by gcongr
      _ = X^(7*R) := by rw [← pow_mul,mul_comm]
      _ ≤ X^b := pow_le_pow_right₀ hx hb

end Window.Pairs
