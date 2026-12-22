module

public import EH26.Transition51

/-! The local language hypothesis is discharged for the actual
scheme. All coefficient lists and lower tests use the same family. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Sweep51
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Natural Option50
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {T : EndTest B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
open Sweep50 Cert50
variable {D : Ready P} (w : Witnesses D)

abbrev scheme (ps : Polys P) := Scheme50.actual D (diagonal w.U) w.ivK w.samples ps w.φ

theorem answered (ps : Polys P) (tests : Tests) (a : Entries (Group (w.U.Power P.N.F))) :
    Answered (scheme w ps) (Natural.value (w.U.Power P.N.F))
      (Cert50.lower (scheme w ps) l.back tests w.lifted a) :=
  w.answered ps (Transition51.local_move _ _ _ _ _ _) tests a

abbrev priorTape := copyTape (diagonal w.U) ∘ active D

end EH26.Frame.Sweep51
