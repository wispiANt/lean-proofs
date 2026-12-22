module

public import EH26.Dominance53

@[expose] public section
noncomputable section
namespace EH26.Frame.Dominance53
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Lean.Grind.Preorder (lt_trans)
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Sweep50.Witnesses D) (cs : List B)
open Cert50 Linear Sweep51 Option50
open Lead52

abbrev Roles (P : Placed s l c v iv J deg) (cs : List B) :=
  Key (fun r => P.layout.dim (cs.get r))

end EH26.Frame.Dominance53
