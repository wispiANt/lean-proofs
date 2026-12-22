module

public import EH26.ObserveRows

/-! The exit question and its scheduled test share one posterior update. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}

open Laws (Batches)

namespace Clock
variable {S : Source k d} {v : Nat → Rat} {m : Nat} {z : Trace}

def span (F : Frame k d) (i n : Nat) := List.range' (i*F.q) (n*F.q)

theorem head (F : Frame k d) (i n : Nat) :
    span F i (n+1) = row F i ++ span F (i+1) n := by
  rw [span,row,span,Nat.succ_mul,Nat.succ_mul,Nat.add_comm (n*F.q),List.range'_append_1]

end Clock
end EH26.Observe
