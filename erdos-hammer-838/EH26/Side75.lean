module

public import EH26.Entries75

/-! For represented forms the two generated sides are the two
scripts, so the generated menu passes exactly when the comparison
holds on the array between the anchors. -/

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace EH26.Frame.Side75
open Std Lean.Grind Linear Describe60 Pass62 Erdos838.Group Linked75 Entries75 Trajectory
open Truth67 (Expr)
open Sweep.Scalar Sweep.Scalar.Field.Uni
open Sweep.Scalar.Field (Sign Tree)
open Cert50 (Tests)
open scoped Classical
set_option maxHeartbeats 1000000

/-- An increasing selection with prescribed colors. -/
structure Shown {B : Type} (c : Index → B) (n : Nat) (color : Nat → B) (f : Nat → Index) : Prop where
  inc : ∀ i j, i < j → j < n → f i < f j
  color : ∀ i, i < n → c (f i) = color i

end EH26.Frame.Side75
