module

public import EH26.Tail

/-! A rational name of the limiting constant. The precision index is a bit count.
The tail threshold for the original point counts need not be known. -/

@[expose] public section
namespace EH26.Tail
open Erdos838.Core EH26.Geo

def unitAt (k : Nat) : Rat := 1 / (↑(2^k : Nat) : Rat)
theorem unit_pos (k : Nat) : 0 < unitAt k := by
  have h : 0 < (↑(2^k : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
  exact (Rat.lt_div_iff h).mpr (by rw [Rat.zero_mul]; decide)

def center (b : Rat → Box) (k : Nat) := mid (b (unitAt k))

structure Certified (a : Nat → Rat) (b : Rat → Box) : Prop where
  encloses : ∀ ε, 0 < ε → Encloses (cuts a) (b ε)
  width : ∀ ε, 0 < ε → (b ε).2 - (b ε).1 < ε

end EH26.Tail
