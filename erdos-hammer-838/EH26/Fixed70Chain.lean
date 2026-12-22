module

public import EH26.Batch69
public import EH26.Fixed70Layout

@[expose] public section
namespace EH26.Frame.Fixed70
open Std Trajectory Cert50 Describe60 Pass62 Linear
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open scoped Classical
set_option maxHeartbeats 3000000
set_option quotPrecheck false
variable {A B : Type} [DecidableEq B] {a n : Nat}
  (s : Schedule A) (z : Round A B) (ans : Cert64.Answer)
  (p : Cert64.Step) (T : Tests)
  (b : Cert64.Base) (l : Block b.rows b.cols)
  (u : Truth67.Menu B a)
local notation "D" => Table66.raw s z ans p T

def emit := { p with body := .inr (Fixed67.compile s z ans p T) }

def push (q : Cert64.Chain A) : Cert64.Chain B :=
  .fixed q (emit s z ans p T) z (Fixed67.plan D) (D).recipe T

end EH26.Frame.Fixed70
