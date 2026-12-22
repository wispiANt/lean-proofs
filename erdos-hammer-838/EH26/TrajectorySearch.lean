module

public import EH26.ExtractExperiments
public import EH26.RenderStable
public import EH26.TrajectoryModel

/-! Interface to the geometric positive stream. Only the two finite
translations are left as inputs to this construction. A single fixed
valued extension can be used for all valid tables of all families. -/

@[expose] public section
namespace EH26.Trajectory
open EH25.SweepCodes EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open VisitTree EH26.Frame.Linear
open EH26.Geo.Words.Game EH25.Opt

variable {A D U Z B C S W V T : Type}
    {p : Spec A D U Z B C S W V} [DecidableEq A] [Inhabited Z]

def Target.InModel {a : Render p (ops R) T} (g : Target a)
    (t : Table A D U) (u : Ultra Trials) :=
  ∃ c : Index → g.Color, Index.painted c ∧
    ∃ v : Index → Tape (Scalar u), Profile g.schedule (g.board.Test t) c v

theorem in_model {u : Ultra Trials} (h : Fine u) (a : Render p (ops R) T) (as : List A)
    (t : Table A D U) :
    p.sweepWin as t ↔ Target.InModel (compile a as t) t u := by
  let g := compile a as t
  constructor
  · intro k
    obtain ⟨c,dense⟩ := Index.colored g.schedule
    exact ⟨c,dense,(h.criterion (g.board.checklist t) dense).mp
      (fun n => ⟨n+1,Nat.le_succ _,(compile_iff a as t _).mpr (k _ (Nat.succ_pos _))⟩)⟩
  · rintro ⟨c,dense,v,q⟩
    exact arbitrary_model as t (ivt u) a c v dense q

/-- Application input. Names and alphabets may vary with the family.
Chronological and slope order checks are provided by EH25. -/
structure Presentation (family : Family) where
  Name : Type
  Copy : Type
  Label : Type
  Move : Type
  Reply : Type
  Record : Type
  Saved : Type
  Common : Type
  Private : Type
  Symbolic : Type
  spec : Spec Name Copy Label Move Reply Record Saved Common Private
  scalar : Render spec (ops R) Symbolic
  names : List Name
  copies : List Copy
  nameEq : DecidableEq Name
  copyEq : DecidableEq Copy
  filler : Inhabited Move
  unique : names.Nodup
  allNames : ∀ x, x ∈ names
  allCopies : ∀ x, x ∈ copies
  correct : Marked family ↔ spec.marked

namespace Presentation
variable {family : Family} (d : Presentation family)

attribute [local instance] Presentation.nameEq Presentation.copyEq Presentation.filler

abbrev Code := Table d.Name d.Copy d.Label
def tables : List d.Code := d.spec.alternatives d.names d.copies

def admits (u : Ultra Trials) (t : d.Code) :=
  Target.InModel (compile d.scalar d.names t) t u

theorem criterion {u : Ultra Trials} (h : Fine u) :
    Marked family ↔ ∃ t ∈ d.tables, d.admits u t := by
  rw [d.correct,d.spec.reduction d.names d.copies d.allNames d.allCopies d.unique]
  exact exists_congr fun t => and_congr_right fun _ => in_model h d.scalar d.names t

end Presentation

end EH26.Trajectory
