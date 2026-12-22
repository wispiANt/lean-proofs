module

public import EH26.Assembly75
public import EH26.Pad74

/-! The wire format stores each answer once and repeats it in the step.
No check, table, program or batch part reads that copy, so replacing it
changes nothing. The copy is removed one definition at a time. -/

@[expose] public section
namespace EH26.Frame.Tag75
open Std Trajectory Cert50 Cert64 Run70 Test69 Describe60 Wire72
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
set_option maxHeartbeats 1000000
variable {a : Nat}

def stepTag (p : Step) (ans : Answer) : Step := { p with body := .inl ans }
def rowTag (v : Input a) (ans : Answer) : Input a := { v with step := stepTag v.step ans }
def tag (v : Stage a) : Stage a :=
  ⟨rowTag v.row v.ans,v.ans,v.aux.map fun w => ⟨w.back,w.width,rowTag w.row w.ans,w.ans⟩⟩

end EH26.Frame.Tag75
