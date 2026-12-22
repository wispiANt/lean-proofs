module

public import EH26.FrameCells
public import EH26.FramePattern

/-! A rational dependence of natural values at the actual
parameters transfers over a forced pure field type. Clear powers first,
then transfer just two integer bounds in the ordered field. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Cells
open Lean.Grind Std EH26.Sweep.Scalar.Field.Uni Natural
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
variable {L : Language F} {n : Nat} {xs ys : List F} {bs : List (Band F)}

variable {A : Type}

def weights (g : A → List F → F) (z : List F) (as : List A) :=
  as.foldr (fun i x => val (g i z) + x) 0

end EH26.Frame.Cells
