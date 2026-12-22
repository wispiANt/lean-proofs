module

public import EH26.Fixed70Chain
public import EH26.Parser70

/-! A deterministic final pass consumes the entire accepted prefix.
The selected block and labels stay the same through the final seed. -/

@[expose] public section
namespace EH26.Frame.Last70
open Std Trajectory Cert50 Cert64 Run70 Describe60
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
set_option maxHeartbeats 4000000
set_option quotPrecheck false
variable {A B : Type} {a : Nat} [DecidableEq A] [DecidableEq B]
  (b : Base) (l : Block b.rows b.cols) (s : Schedule A) (z : Round A B)
  (v : Input a) (ans : Answer) (vs : List (Input a)) (T : Tests)

def menu (z : Round A B) (v : Input a) : Truth67.Menu B a :=
  ⟨v.common,z.new.zip v.column,v.obs z⟩

end EH26.Frame.Last70
