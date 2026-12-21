module
public import EH26.TrajectoryPolicy
@[expose] public section
noncomputable section
namespace EH26.Trajectory
open EH25.SweepOrder EH25.SweepCodes EH26.Sweep EH26.Sweep.Scalar
open EH26.Sweep.Scalar.Field.Uni

namespace Round
variable {L K F : Type} (l : Round L K) (r : Nat → L)
theorem traverse (pol : l.Policy F) (h : l.Trace F) (is : List Nat)
    (k : l.Trace F → Prop) (win : ∀ ts, (l.field r pol).Played h is ts → k ts) :
    l.Traverse r is k := by
  induction is generalizing h k with
  | nil => exact win _ (.done _)
  | cons i is ih =>
    exact ⟨pol.propose h i,fun b legal =>
      ih ((l.field r pol).next h i b) _ (fun _ play => win _ (.visit legal play))⟩
end Round
end EH26.Trajectory
