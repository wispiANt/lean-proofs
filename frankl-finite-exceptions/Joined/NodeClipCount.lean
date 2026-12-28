module

public import Joined.NodePriceTilt

@[expose] public section

open Window
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_clip_count (H L : ℕ) (X Y : ℝ) (hx : 0 ≤ X+Y) (hu : X+Y ≤ 1/2)
    (h : ((H:ℝ)+L)*(2*(X+Y)) ≤ 1) :
    ((Ioc (-(H:ℤ)) L).card:ℝ)*(Real.exp (X+Y)-1) ≤ 1 := by
  have hv := (node_price_tilt 1 1 (X+Y) (X+Y) hx hx (by simp) (by linarith)
    (by simpa using hu)).2.2 le_rfl
  have hc : (Ioc (-(H:ℤ)) L).card = H+L := by rw [Int.card_Ioc]; omega
  rw [hc, Nat.cast_add]
  exact le_trans (mul_le_mul_of_nonneg_left (show Real.exp (X+Y)-1 ≤ 2*(X+Y) by
    simpa using hv) (by positivity)) h

end Window.Pairs
