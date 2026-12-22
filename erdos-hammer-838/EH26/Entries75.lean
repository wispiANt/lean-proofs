module

public import EH26.Exact75
public import EH26.Linked75

/-! After substitution every entry of an answered sweep is a
rational form on the common tuple and the local columns it reads, chosen
by their colors. Write the entries on each side of a comparison as one
script. The formal group, the homogeneous array and the original data all
evaluate this same script. -/

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace EH26.Frame.Entries75
open Std Lean.Grind Linear Describe60 Pass62 Erdos838.Group Linked75 Column67
open Truth67 (Expr)
open Sweep.Scalar Sweep.Scalar.Field.Uni
open Sweep.Scalar.Field (Sign Tree)
open Cert50 (Tests)
open scoped Classical

section script
variable {b : Nat} {B : Type} [DecidableEq B] (T : Tests) (back : Bool) (decode : Fin b → B)

/-- Colors at the physical positions of one side. -/
def tint (w : Word b) (s : Bool) (i : Nat) : B := decode (Symbols61.colors w s (pos back w.n i))

end script

end EH26.Frame.Entries75
