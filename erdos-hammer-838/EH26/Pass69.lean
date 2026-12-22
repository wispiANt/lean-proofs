module

public import EH26.Order69
public import EH26.Race69
public import EH26.Seed69
public import EH26.Test69

/-! The accepted description contains the actual job and both scalar tests.
The existing suffix of jobs and extra scalar conditions may be arbitrary. -/

@[expose] public section
namespace EH26.Frame.Pass69
open Linear Std Trajectory Cert50 Describe60 Pass62 Symbols61
open Sweep Sweep.Flags Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum Test69
open Chain65 (Prescription word)
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option quotPrecheck false
variable {A B D : Type} [DecidableEq A] [DecidableEq B] [DecidableEq D] {n a r : Nat}
  (s : Schedule A) (z : Round A B) (ans : Cert64.Answer)
  (step : Cert64.Step) (T : Tests)
  (base : Cert64.Base) (l : Block base.rows base.cols)
  (ts : List Cert64.Step) (endTests : Tests)
  (jobs : List (Truth65.Job base.alphabet))
  (rows : Slots68.Rows z.new.length a)
  (observations : List (List B × Term × Field.Sign × Truth67.Expr a))
  (m : Pivot57.Menu z.new.length r D (Fin a ⊕ Fin a) (Fin l.length))
  (o : Pivot.OrderTable (Fin a ⊕ Fin a))

def localOK (C : Syntax60.Cert A B) (prev : Cert64.Chain A) : Bool :=
  Table66.checked s z ans step T && decide (step.alphabet ≤ base.alphabet) &&
    Shape68.check C (code z) rows &&
    Marks68.check C (Slots68.menu C (code z) rows observations) prev

end EH26.Frame.Pass69
