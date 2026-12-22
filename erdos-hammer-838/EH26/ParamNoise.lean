module

public import EH26.ParamVariation

/-! A bound for the whole transcript. There are no per-instant
roundoff terms. All one-bit allowances are simultaneous averages. -/

@[expose] public section
namespace EH26.Param
open Cells.Grid Registers Erdos838.Core EH25.Geo

def distance {X : Type} (xs : List X) (es : List (Event X)) (d : Nat) :=
  total es (fun e => total xs (variation xs e (d^2)))

theorem bit_count (d : Nat) : 4*d^3*d^2 ≤ 2^(8*logL d) := by
  have g : d ≤ 2^logL d := Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
    (Nat.pow_le_pow_right (by decide) (by unfold logL; omega))
  rw [Nat.mul_assoc,← Nat.pow_add,show (4:Nat) = 2^2 by decide]
  have e := Nat.mul_le_mul_left (2^2) (Nat.pow_le_pow_left g (3+2))
  rw [← Nat.pow_mul,← Nat.pow_add] at e
  exact Nat.le_trans e (Nat.pow_le_pow_right (by decide) (by unfold logL; omega))

theorem tail_price {d F E : Nat} (bound : E ≤ F*d^3) (N : Nat) :
    4*((E:Rat)*((N:Rat)*((d^2:Nat):Rat))/(2:Rat)^(8*logL d)) ≤ ((N*F:Nat):Rat) := by
  have v := Nat.mul_le_mul_left (N*F) (bit_count d)
  have r := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right (N*d^2) bound)
  have u : 4*(E*(N*d^2)) ≤ N*F*2^(8*logL d) := Nat.le_trans r (by grind)
  have a := Rat.natCast_le_natCast.mpr u
  apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (n:=8*logL d)
    (show (0:Rat) < 2 by decide))
  rw [Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (by decide)))]
  simpa only [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat] using a

theorem one_bit {X : Type} (xs : List X) (es : List (Event X)) {d F : Nat}
    (p : 0 < d) (bound : es.length ≤ F*d^3)
    (small : ∀ e ∈ es, ∀ x ∈ xs, e.cell x < d^2)
    (tv : 40*(logL d:Rat)*distance xs es d ≤ (xs.length:Rat)*F) :
    prod es (fun e => e.noise xs) ≤ ((2:Rat)^xs.length)^F := by
  rw [← pow_exp]
  apply noise_bound xs es (Nat.pow_pos p) small (8*logL d)
  have eq : distance xs es d = total es (loss xs) :=
    total_eq _ _ _ (fun e he => (loss_eq xs e (small e he)).symm)
  have t := tail_price bound xs.length
  have nn : 0 ≤ total es (loss xs) := total_nonneg _ _
    (fun _ _ => total_nonneg xs _ (fun _ _ => disc_nn _))
  have big := Rat.natCast_le_natCast.mpr (show 1 ≤ logL d by unfold logL; omega)
  rw [Rat.natCast_ofNat] at big
  have u := Rat.mul_le_mul_of_nonneg_right big nn
  rw [eq,← Rat.natCast_mul] at tv
  rw [Rat.natCast_mul (a:=8),Rat.natCast_ofNat]
  grind

end EH26.Param
