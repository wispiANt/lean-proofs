module

public import Joined.NodeRoundClip

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_parent_room {m N r b K g L M f : ℕ}
    (hrows : 5*b ≤ 3*r) (hLM : L ≤ M) (hMK : 8*M ≤ K) (hMg : 8*M ≤ g)
    (hI : r*K ≤ m) (hO : 4*(r*g) ≤ 5*N) (hf : 4*f ≤ b*g)
    (i : ℤ) (hl : -((b:ℤ)*M) ≤ i) (ht : i ≤ (b:ℤ)*L) :
    0 ≤ ((b*K:ℕ):ℤ)+i ∧ (0:ℤ)+((b*K:ℕ):ℤ)+i ≤ m ∧
    0 ≤ ((b*g-f:ℕ):ℤ)-i ∧ (0:ℤ)+((b*g-f:ℕ):ℤ)-i ≤ N := by
  have hm := Nat.mul_le_mul_left b hLM
  have hk := Nat.mul_le_mul_left b hMK
  have hg := Nat.mul_le_mul_left b hMg
  have hu := Nat.mul_le_mul_right K hrows
  have hv := Nat.mul_le_mul_right g hrows
  rw [← Nat.mul_assoc,Nat.mul_comm b 8,Nat.mul_assoc] at hk hg
  rw [Nat.mul_assoc,Nat.mul_assoc 3] at hu hv
  rw [← Nat.cast_mul] at hl ht
  omega

end Window.Pairs
