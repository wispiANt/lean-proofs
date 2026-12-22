module

public import EH26.NoiseMeter

/-! At most one nontrivial affirmative answer per slot. The argument
uses all labels of each later support, including unrealized labels. -/

@[expose] public section
noncomputable section
namespace EH26.Noise.Side
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open scoped Classical
variable {k d m s : Nat} {S : Source k d} {v : Nat → Rat} {z : Trace}

def step (d s l : Nat) := beginAt d s + 2*l

theorem room (d : Nat) (hs : s < m) {l} (hl : l ≤ Param.cutoff d) :
    step d s l + 2 ≤ beginAt d m := by
  have b := Clock.advance (d:=d) hs
  unfold step
  unfold block at b
  omega

end EH26.Noise.Side
