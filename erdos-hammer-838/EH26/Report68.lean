module

public import EH26.Truth67Menu

/-! Read the generated Truth67 menu on the physical word. The color comes
from the traversal rank while the formal symbol is indexed by physical
position. In particular reversal acts on colors, not on symbol ranks. -/

@[expose] public section
namespace EH26.Frame.Report68
open Std Cert50 Describe60 Pass62
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
variable {B : Type} [DecidableEq B] {k d a : Nat}
  (block : Block k d) (x : Matrix R k d) (h : Independent x block)
  (u : Truth67.Menu B a) (T : Tests) (back : Bool) (n : Nat) (f : Nat → B)

def physical := (List.range n).map (f ∘ pos back n)

omit [DecidableEq B] in
@[simp] theorem length : (physical back n f).length = n := by simp [physical]

end EH26.Frame.Report68
