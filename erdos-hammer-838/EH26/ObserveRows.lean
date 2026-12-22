module

public import EH26.ObserveBatches

/-! Pricing a row of q instants, and the threshold check for a paired test. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}

open Laws (Batches)

namespace Clock
variable (S : Source k d) (v : Nat → Rat) (z : Trace)

def row (F : Frame k d) (i : Nat) := List.range' (i*F.q) F.q

end Clock
end EH26.Observe
