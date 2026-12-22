module

public import EH26.Run71

/-! The state of the compiler determines its exact outgoing prescription.
The initial test list or the preceding menu is recovered from this state. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Run71
open Run70 Std Trajectory Cert50 Cert64 Test69 Describe60
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open scoped Classical
set_option maxHeartbeats 4000000
set_option quotPrecheck false
set_option linter.unusedSectionVars false
variable {a n : Nat} {A B : Type} (O : Sweep.Pivot.OrderTable (Order69.Label a)) (ord : Truth70.Valid O) (b : Base) (l : Block b.rows b.cols)
  (x : b.pattern.Data) (h : Independent x l)
  (div : Linear.Divisible (Formal Nat R))

def prescription (n : Nat) : {Y : Type} → [DecidableEq Y] →
    Top a Y → Chain65.Prescription Y (Formal Nat R)
  | _, _, .start T => Start66.initial T
  | _, _, .answer _ _ C decodeY encodeY rowsY obsY =>
    let u := Slots68.menu C encodeY rowsY obsY
    let obs := Marks68.observe l u C.tests C.l.back decodeY n
    let blocks := Slots68.blocks l n C.l.back rowsY obs
    let keys := Fit70.keysFor C.l.back O n
    let es := Chain68.entries C (Order71.pre O l x h n C encodeY rowsY) keys blocks (basis x l h) encodeY
    Chain65.afterAnswer div C es n

end EH26.Frame.Run71
