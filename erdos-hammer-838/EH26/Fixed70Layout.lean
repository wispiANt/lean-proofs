module

public import EH26.Fixed70
public import EH26.Race69
public import EH26.Seed69Tuple

/-! Fixed plans are read in physical order. The seed involution cancels
the traversal direction, including in the incoming mark list. -/

@[expose] public section
namespace EH26.Frame.Fixed70
open Std Trajectory Cert50 Describe60 Pass62 Syntax60 Linear
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open scoped Classical
set_option maxHeartbeats 1500000
set_option quotPrecheck false
variable {A B : Type} [DecidableEq B] {a k d n : Nat}
  (D : Cert A B) (l : Block k d) (x : Matrix R k d) (h : Independent x l)
  (u : Truth67.Menu B a)

def shape := u.common.length == D.recipe.oldCommon + D.size &&
  D.l.new.all fun c => (Truth67.slots u (some c)).length == Fill62.block D

end EH26.Frame.Fixed70
