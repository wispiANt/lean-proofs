module

public import EH26.Batch71
public import EH26.Run70

@[expose] public section
namespace EH26.Frame.Run71
open Run70 Trajectory Cert50 Cert64 Test69 Sweep.Scalar.Field.Uni R.Enum
variable {a : Nat} {A B : Type} (O : Sweep.Pivot.OrderTable (Order69.Label a)) (b : Base) (l : Block b.rows b.cols)

def push [DecidableEq A] [DecidableEq B] (s : Schedule A) (z : Round A B)
    (v : Input a) (ans : Answer) (T : Tests) (prev : Output b.alphabet a A) :
    Option (Output b.alphabet a B) :=
  let C := Table66.pass s z ans v.step T
  let rows := v.rows z.new.length
  let os := v.obs z
  if Pass69.localOK s z ans v.step T b rows os C prev.top.chain &&
      edge l (Slots68.menu C (code z) rows os) prev.top C then
    some ⟨.answer prev.top.chain v.step C (decode z) (code z) rows os,
      Batch71.part O s z ans v.step T b l rows os :: prev.parts⟩
  else none

end EH26.Frame.Run71
