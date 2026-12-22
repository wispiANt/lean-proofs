module

public import EH26.ObserveCalibrate
public import EH26.ObserveMeter

/-! A controller may interleave ordinary questions with regular tests. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}

open EH25.Opt (cap)

inductive Move (P : Posterior F) where
  | regular (r : Rule P)
  | side (Y : Type) (f : Point → Y)

namespace Move

def test : Move P → Stage P
  | regular r => r.test
  | side _ f => Stage.plain P f

end Move

end EH26.Observe
