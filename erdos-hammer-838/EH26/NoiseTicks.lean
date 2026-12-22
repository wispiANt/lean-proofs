module

public import EH26.NoisePersist

/-! Evaluate both ledgers at every kind of padded instant. -/

@[expose] public section
noncomputable section
namespace EH26.Noise.Side
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open scoped Classical
variable {k d m s l : Nat} {S : Source k d} {v : Nat → Rat} {z : Trace}

def endStep (d s : Nat) := beginAt d s + 2*(Param.cutoff d+1)
def codes (k d : Nat) := d^48*((Source.H k d + Source.H k d)*(Source.H k d + Source.H k d))+1

end EH26.Noise.Side
