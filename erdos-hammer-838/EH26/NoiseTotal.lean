module

public import EH26.NoiseSlot

/-! Average over supported paths only after summing the slot charges.
The existing bound on live regular tests then pays for all forces. -/

@[expose] public section
noncomputable section
namespace EH26.Noise.Side
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open EH25.Opt (cap)
open scoped Classical
variable {k d m : Nat} {S : Source k d} {v : Nat → Rat} {z : Trace}

theorem grouped (d m : Nat) (f : Nat → Rat) :
    total (List.range (beginAt d m)) f = total (List.range m) (fun s => total (chunk d s) f) := by
  induction m with
  | zero => simp [beginAt,total]
  | succ m ih =>
    rw [List.range_succ,total_append,total,total,Rat.add_zero,← ih,
      List.range_eq_range',List.range_eq_range',beginAt,Nat.succ_mul,← List.range'_append_1,
      Nat.zero_add,total_append]
    rfl

end EH26.Noise.Side
