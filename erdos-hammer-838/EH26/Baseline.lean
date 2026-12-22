module

public import EH26.LaterResult

/-! The unconditional convergence theorem for the count that includes the empty set. -/

@[expose] public section
namespace EH26.Round34
open EH26.Sweep.Scalar.Field.Uni EH26.Tail
open R (rat)

theorem convergence {f : Nat → Nat} (h : Joint.Count f) :
    Joint.Converges (Joint.ratio f) Joint.coefficient :=
  Joint.limit Later.lift h

theorem original :
    Joint.Converges (Joint.ratio Original.includingEmpty) Joint.coefficient :=
  convergence (.inl rfl)

end EH26.Round34
