module

public import EH26.BandFrame
public import EH26.RegisterPair

/-! Reconstruction from the old-tree split posteriors and the actual band
order. The orientation is fixed on each binary split. Count only the
ordered pairs with the earlier point first. -/

@[expose] public section
namespace EH26.Registers
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo
open EH26.Extract
variable {X : Type} {k d : Nat}

structure Trace (X : Type) where
  label : X → Point
  good : X → Bool
  stage : X → X → Nat

namespace Trace
variable (a : Trace X) (F : Band.Frame k d)

def deficit (x y : X) : Prop :=
    a.good x ∧ a.good y ∧ (a.label x).x < (a.label y).x ∧
    ((F.gap (a.label x) (a.label y)):Rat) < (price k (a.stage x y) - eta k) * d

end Trace
end EH26.Registers
