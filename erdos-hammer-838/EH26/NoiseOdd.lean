module

public import EH26.NoiseTicks

/-! A force on a nonsingleton support is paid from the preceding
regular tests in its own slot. No union over the slots is needed. -/

@[expose] public section
noncomputable section
namespace EH26.Noise.Side
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open scoped Classical
variable {k d m s : Nat} {S : Source k d} {v : Nat → Rat} {z : Trace}

def rate (d : Nat) := 2*(d:Rat)/(Param.cutoff d:Rat)

theorem rate_nn (p : 0 < d) : 0 ≤ rate d :=
  div_nn (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (Rat.natCast_pos.mpr (Param.cutoff_pos p))

end EH26.Noise.Side
