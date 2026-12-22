module

public import EH26.RegisterExits

/-! The finite-precision charge is independent of the
numbers of trees and leaves used to clear denominators. -/

@[expose] public section
namespace EH26.Registers.Rows
open Erdos838.Core Erdos838.Extraction EH25.Geo EH25.Opt
open Extract (Register)
variable {X I : Type} [DecidableEq I] {k n m d : Nat} {ε : Rat}
variable {a : Account X I} {p : Pruning (X × Nat)} {q : Nat} {R : I → Register k n m d ε}
    (z : Rows a p q R)

def roundoff (L S q B m : Nat) := (L:Rat)*S*q*(B*radius m)

theorem precision_at {B : Nat} (i : I) (s : Nat)
    (few : (z.slot i s).as.length + (z.slot i s).bs.length ≤ B) :
    z.precision i s ≤ a.weight i * ((q:Rat)*(B*radius m)) := by
  have cap := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr few)
    (Rat.le_of_lt (radius_pos m))
  rw [Rat.natCast_add] at cap
  have g : (z.slot i s).error m / (z.N i:Rat) ≤ B*radius m := by
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (z.slot i s).many)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (z.slot i s).many))]
    have := Rat.mul_le_mul_of_nonneg_left cap (Rat.natCast_nonneg (a:=z.N i))
    unfold Extract.Slot.error Log.censusError
    grind
  rw [precision,z.bands,Rat.mul_comm (q:Rat) (a.weight i),Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left g Rat.natCast_nonneg)
    (freq_nn ..)

theorem precision_bound {B : Nat}
    (few : ∀ i ∈ a.ids, ∀ s ∈ a.slots, (z.slot i s).as.length + (z.slot i s).bs.length ≤ B) :
    a.sum z.precision ≤ roundoff a.xs.length a.slots.length q B m := by
  let b := (a.slots.length:Rat)*q*(B*radius m)
  have h (i : I) (hi : i ∈ a.ids) : total a.slots (z.precision i) ≤ a.weight i*b := by
    have v := total_le a.slots _ (fun _ => a.weight i*((q:Rat)*(B*radius m)))
      (fun s hs => z.precision_at i s (few i hi s hs))
    rw [total_const] at v
    unfold b
    grind
  have v := total_le a.ids _ _ h
  rw [← a.average (fun _ => b),a.law.constant] at v
  unfold Account.sum roundoff
  unfold b at v
  grind

end EH26.Registers.Rows
