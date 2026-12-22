module

public import EH26.Coeff55Table
public import EH26.Combined55
public import EH26.Joint55
public import EH26.Support56

/-! The bounded response is included in the lower list. The same
table determines the strict inequalities and every reconstructed row. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Round55
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Rank54 Dispatch55
open Valued.Indexed hiding Index Source
open scoped Classical
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Witnesses D) (ps : Polys P)

variable (a : Entries (Group (w.U.Power P.N.F)))

open Lead52

def common := Valued.Indexed.Source.both (Joint54.source w ps a.common.length) (Support56.source w)

def full (m : Nat) := Combined55.combine (common w ps a)
  (Response55.transitions w ps a m)

end EH26.Frame.Round55
