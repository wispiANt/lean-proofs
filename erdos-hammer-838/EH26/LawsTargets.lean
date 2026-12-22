module

public import EH26.LawsRealize
public import EH26.ObserveSchedule

/-! Rational thresholds for the observed clock. At zero use the exact
initial atom. Thereafter round each clipped target down to a whole bit. -/

@[expose] public section
namespace EH26.Laws.Clock
open Erdos838.Core EH25.Geo Registers
variable {k d : Nat}

def dy (j : Nat) := (1/2:Rat)^j

theorem dy_eq (j : Nat) : dy j * ((2^j:Nat):Rat) = 1 := by
  rw [dy,Rat.natCast_pow,Rat.natCast_ofNat,← pow_mul]
  rw [show (1/2:Rat)*2 = 1 by decide +kernel,one_pow]

theorem dy_unit (j : Nat) : dy j ≤ 1 := by
  have e := pow_mono (show (0:Rat) ≤ 1/2 by decide +kernel)
    (show (1/2:Rat) ≤ 1 by decide +kernel) j
  rwa [one_pow] at e

theorem dy_le {n m : Nat} (h : m ≤ n) : dy n ≤ dy m := by
  have p := Rat.natCast_pos.mpr (show 0 < 2^m by exact Nat.pow_pos (by decide))
  apply Rat.le_of_mul_le_mul_right _ p
  rw [dy_eq]
  have u := Rat.mul_le_mul_of_nonneg_left
    (Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (n:=2) (by decide) h))
    (Rat.le_of_lt (show 0 < dy n from Rat.pow_pos (by decide +kernel)))
  rwa [dy_eq] at u

theorem initial {n : Nat} (h : 0 < n) :
    Box (n:Rat)⁻¹ n.log2 2 ∧ (n:Rat)⁻¹ ≤ dy n.log2 := by
  have p := Rat.natCast_pos.mpr h
  have a := Rat.inv_pos.mpr p
  have u : (n:Rat)⁻¹ ≤ dy n.log2 := by
    apply Rat.le_of_mul_le_mul_right _ p
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt p)]
    have e := Rat.mul_le_mul_of_nonneg_left
      (Rat.natCast_le_natCast.mpr (Nat.log2_self_le (Nat.ne_of_gt h)))
      (Rat.le_of_lt (show 0 < dy n.log2 from Rat.pow_pos (by decide +kernel)))
    rwa [dy_eq] at e
  refine ⟨Box.dyadic a (Rat.le_trans u (dy_unit _)) _ ?_ u,u⟩
  apply Rat.le_of_mul_le_mul_right _ p
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt p)]
  have e := Rat.mul_le_mul_of_nonneg_left
    (Rat.natCast_le_natCast.mpr (Nat.le_of_lt (Nat.lt_log2_self (n:=n))))
    (Rat.le_of_lt (show 0 < dy (n.log2+1) from Rat.pow_pos (by decide +kernel)))
  rw [dy_eq] at e
  exact e

theorem rounded {r : Rat} (p : 0 ≤ r) : Box (dy r.floor.toNat) r 2 := by
  have e := one_floor r 1 p
  simp only [Rat.natCast_ofNat,Rat.mul_one] at e
  have h := Box.half.pow r.floor.toNat
  simp only [Rat.mul_one,Rat.mul_zero] at h
  apply h.move <;> grind

end EH26.Laws.Clock
