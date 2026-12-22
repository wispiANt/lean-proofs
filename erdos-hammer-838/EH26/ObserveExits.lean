module

public import EH26.LawsExits
public import EH26.ObserveSlots

/-! Slot exits really attain their thresholds on every supported trajectory. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}


theorem singleton {x} (hx : x ∈ P.xs) (size : P.xs.length ≤ 1) : P.μ x = 1 := by
  have a := P.normal
  generalize P.xs = xs at hx size a
  match xs with
  | [] => contradiction
  | [y] => rw [List.mem_singleton.mp hx]; rwa [total,total,Rat.add_zero] at a
  | _::_::_ => simp at size

end EH26.Observe
