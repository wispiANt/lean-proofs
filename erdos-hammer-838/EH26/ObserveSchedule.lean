module

public import EH26.ObserveExits

/-! Supply the actual schedule and old register exits from the clock. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}

namespace Clock

structure Targets (F : Frame k d) (m : Nat) (v : Nat → Rat) where
  target : Nat → Rat
  close : ∀ i ≤ m, Box (v i) (target i) 2
  first : v 0 = (F.pts.length:Rat)⁻¹
  inc : ∀ i < m, v i ≤ v (i+1)
  unit : ∀ i ≤ m, v i ≤ 1

end Clock
end EH26.Observe
