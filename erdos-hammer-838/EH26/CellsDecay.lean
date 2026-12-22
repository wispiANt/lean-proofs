module

public import EH26.CellsScale

/-! A fork costs twice the number of bits in the earlier register
string. The current slot has enough precision to pay that cost and
all erasure fibers, leaving at least r bits. -/

@[expose] public section
namespace EH26.Cells.Scale
open Geo.Words.Game.Marker

def dyad (n : Nat) : Rat := ((2^n:Nat):Rat)

theorem pos (n : Nat) : 0 < dyad n := Rat.natCast_pos.mpr (Nat.pow_pos (by decide))

theorem one (n : Nat) : 1 ≤ dyad n := by
  have h := Rat.natCast_le_natCast.mpr (show 1 ≤ 2^n from Nat.pow_pos (by decide))
  rw [Rat.natCast_ofNat] at h
  exact h

theorem pay (n : Nat) : dyad n * precision n = 1 :=
  Rat.mul_inv_cancel _ (Rat.ne_of_gt (pos n))

theorem dyad_add (a b : Nat) : dyad (a+b) = dyad a * dyad b := by
  unfold dyad; rw [Nat.pow_add,Rat.natCast_mul]

theorem dyad_mul (a b : Nat) : dyad (a*b) = dyad a ^ b := by
  unfold dyad; rw [Nat.pow_mul,Rat.natCast_pow]

theorem discount {n m a : Nat} (h : n+m ≤ a) :
    dyad m * precision a ≤ precision n := by
  apply Rat.le_of_mul_le_mul_left _ (pos n)
  rw [← Rat.mul_assoc,← dyad_add,pay,← pay a]
  exact Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by decide) h)) (precision_range _).1

theorem antitone {n a : Nat} (h : n ≤ a) : precision a ≤ precision n := by
  have e := discount (show n + 0 ≤ a by omega)
  have z : dyad 0 = 1 := by decide
  rwa [z,Rat.one_mul] at e

variable (K b r s count N M : Nat)

theorem transfer :
    dyad (2*cost K b r s)^b *
      (((count*(volume (width K b r) s)^b:Nat):Rat)*((M:Rat)*(N:Rat)*precision (bits K b r s))) ≤
      (count:Rat)*(M:Rat)*(N:Rat)*precision r := by
  have t := discount (n:=r) (m:=2*cost K b r s*b + cost K b r s*b)
    (a:=bits K b r s) (by have := slack K b r s; omega)
  rw [dyad_add,dyad_mul (2*cost K b r s) b,dyad_mul (cost K b r s) b] at t
  have nn := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a:=count))
    (Rat.natCast_nonneg (a:=M))) (Rat.natCast_nonneg (a:=N))
  have w := Rat.mul_le_mul_of_nonneg_left t nn
  rw [Rat.natCast_mul,Rat.natCast_pow,volume_eq]
  unfold dyad at *
  grind

theorem stop :
    (volume (width K b r) (s+1):Rat)*precision (2*cost K b r (s+1)) ≤ precision r := by
  rw [volume_eq]
  exact discount (by have := grows K b r s; omega)

end EH26.Cells.Scale
