module

public import EH26.Pivot67Checked
public import EH26.Pivot67Mask

/-! A finite rational payload. Both the scalar pivot task and the
physical menu read the same role lists, with no separate allowed graph. -/

@[expose] public section
namespace EH26.Frame.Pivot67
open Sweep Sweep.Flags Trajectory
open Sweep.Scalar Sweep.Scalar.Field.Uni
variable {a k : Nat} {A B : Type}

def compatible [DecidableEq A] (l : Round A B) (decode : Fin a → B) (x y : Fin a) :=
  decide (l.prior (decode x) = l.prior (decode y))

theorem compatible_code [DecidableEq A] (l : Round A B) (decode : Fin a → B)
    (code : B → Fin a) (left : ∀ x, decode (code x) = x)
    (x y : B) (h : l.prior x = l.prior y) : compatible l decode (code x) (code y) = true := by
  simp [compatible,left,h]

end EH26.Frame.Pivot67
