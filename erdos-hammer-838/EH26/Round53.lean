module

public import EH26.Det53
public import EH26.Rivals53
public import EH26.Sweep53Actual
public import EH26.Word53Finite

/-! One step for the common packet, cell and graph requirements and
strict dominance, with the joint pivot comparison for these lower tests.
The general deterministic plan takes its mixed formulas as input. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Round53
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Lead52 Dominance53
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]

theorem deterministic (law : Valued.Laws (Natural.value F)) (p : Det53.Plan B)
    (c : Index → B) (v : Index → Tape F) (a : Entries (Group F)) (xs : List Index) :
    Word53.check p.source (Cert50.selected (Word53.lower p.source) c v a xs).report = true ↔
      (xs ≠ [] → Det53.Realized p c v a xs) :=
  (Word53.check_iff _ _).trans ((Word53.word_iff law p.source c v a xs).trans
    (Det53.source_iff p c v a xs))

variable [DecidableEq B]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Witnesses D)

def initial (B : Type) : Rules B := .check (fun _ => True) (fun _ _ => True)

end EH26.Frame.Round53
