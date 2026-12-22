module

public import EH26.NoiseOdd

/-! Divide the side ledger into slots and the slots into paired steps.
The first two banks pay for the questions and for forced labels. -/

@[expose] public section
noncomputable section
namespace EH26.Noise.Side
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open scoped Classical
variable {k d m s : Nat} {S : Source k d} {v : Nat → Rat} {z : Trace}

theorem paired (j n : Nat) (f : Nat → Rat) :
    total (List.range' j (2*n)) f =
      total (List.range n) (fun l => f (j+2*l)) +
      total (List.range n) (fun l => f (j+2*l+1)) := by
  induction n with
  | zero => simp [total,Rat.zero_add]
  | succ n ih =>
    rw [Nat.mul_succ,← List.range'_append_1,total_append,ih,List.range_succ,total_append,
      total_append]
    simp only [List.range'_succ,List.range'_zero,total,Rat.add_zero]
    grind

def chunk (d s : Nat) := List.range' (beginAt d s) (block d)
def bank (d s : Nat) (f : Nat → Rat) := total (List.range (Param.cutoff d+1))
  (fun l => f (step d s l+1))

theorem split (d s : Nat) (f : Nat → Rat) :
    total (chunk d s) f = total (List.range (Param.cutoff d+1))
      (fun l => f (step d s l)) + bank d s f + f (endStep d s) := by
  rw [chunk,block,← List.range'_append_1,total_append,paired]
  simp only [List.range'_succ,List.range'_zero,total,Rat.add_zero]
  rfl

theorem discount {h} (e : Param.cutoff d+1 ≤ 2^h) :
    ((Param.cutoff d+1:Nat):Rat)*tiny h ≤ 1 := by
  have a := Rat.natCast_le_natCast.mpr e
  rw [Rat.natCast_pow,Rat.natCast_ofNat] at a
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right a (tiny_nn h))
  rw [tiny,← pow_mul,show (2:Rat)*(1/2)=1 by decide +kernel,one_pow]
  exact Rat.le_refl

def overhead (h r : Nat) : Rat := (h:Rat)+r+5

end EH26.Noise.Side
