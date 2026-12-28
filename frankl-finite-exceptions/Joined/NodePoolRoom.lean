module

public import Joined.NodePoolTilts

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_pool_room {b r g H L a z : ℕ} (hb : 5*b ≤ 3*r)
    (ha : 4*(r*g) ≤ 5*a) (hh : 8*H ≤ g) (hl : L ≤ H) (hz : 4*z ≤ b*g) :
    b*(g+H) ≤ a ∧ b*(g+L) ≤ a ∧ z ≤ b*(g-H) ∧ z ≤ b*(g-L) := by
  have h : b*(g+H) ≤ a := by
    nlinarith [Nat.mul_le_mul_right g hb, Nat.mul_le_mul_left b hh]
  have he : z ≤ b*(g-H) := by
    nlinarith [Nat.mul_le_mul_left b (show g ≤ 4*(g-H) by omega)]
  exact ⟨h,(Nat.mul_le_mul_left b (by omega)).trans h,he,
    he.trans (Nat.mul_le_mul_left b (by omega))⟩

end Window.Pairs
