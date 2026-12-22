module

public import EH26.BandIntervals
public import EH26.BandSlide

/-! Construct both interval systems from feasible weights, and
identify the deterministic support of the dense observation. -/

@[expose] public section
namespace EH26.Band.Posterior
open Erdos838.Geometry Erdos838.Core

variable {k d : Nat} {F : Frame k d} (P : Posterior F)
variable {i t : Nat} {x y : Point} {w : Cell → Rat} {p : Point → Rat}

def Cross (t i : Nat) (x y : Point) := Strict (P.square t i x) (P.square t i y)

theorem constant_on_cell
    (I : Intervals P.xs (P.Cross t i) (fun x => w (P.square t i x)))
    (hx : x ∈ P.xs) (hy : y ∈ P.xs) (e : P.square t i x = P.square t i y) (a : Rat) :
    I.sees x a = I.sees y a := by
  have eq := I.canonical x hx y hy (fun z => by unfold Cross; rw [e])
  simp only [Intervals.sees,eq,e]

end EH26.Band.Posterior
