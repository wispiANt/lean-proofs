module

public import EH26.Cert50Extend
public import EH26.Profile50Packet

/-! Keep full answer records as colors after an elimination.
In particular the active slots are chosen for the full alphabet. A
projection of a dense coloring is dense, but a choice of representatives
for projected colors alone need not retain all the original colors. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Cert50
open Std Trajectory Gap45 Min47 Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open EH25.SweepOnline (orient orient_map)
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B C F : Type} [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {v : Index → Tape F} {iv : P.IVT F} {T : Tests}

variable {«recall» : C → B}

variable [DecidableEq B] {J : Window} {deg : Nat} {c : Index → B}
  {P : Placed s l c v iv J deg} (D : Ready P) {a : Entries (Group F)} {u : Rules B}

/-- The active tape, in physical order, before replacing its head by W. -/
def active (i : Index) : Tape P.N.F :=
  push (P.N.r.Z (D.blocks.plan.visit (direction l.back i))) (Profile50.older D i)

end EH26.Frame.Cert50
