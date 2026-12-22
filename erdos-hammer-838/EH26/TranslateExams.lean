module

public import EH26.TranslateCompiler
public import EH26.ValuedProfile

/-! An executable terminal checklist indexed by complete answer records.
Each entry carries one local two-sorted formula, initially pure. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Translate.Script
open EH26.Trajectory EH26.Sweep EH26.Sweep.Scalar
open EH25.SweepOrder EH25.SweepCodes EH25.Opt
open Trajectory.VisitTree (node paths cells)
open Field.Uni (R)
variable {u : Family}

open EH26.Valued (Formula)
variable {L : Type}

abbrev Exam (L : Type) := List L × Valued.Formula

def Machine.exams (m : Machine u L) (t : OptionTable u) : List (Exam L) :=
  let cs := m.letters.list
  (cs.map fun a => ([a],.pure (m.one t a))) ++
  (cs.flatMap fun a => cs.map fun b => ([a,b],.pure (Machine.two t)))

theorem Machine.exams_iff (m : Machine u L) (t : OptionTable u)
    (w : List L) (p : Valued.Formula) :
    (w,p) ∈ m.exams t ↔ ∃ q, m.Test t w q ∧ p = .pure q := by
  simp only [exams,List.mem_append,List.mem_map,List.mem_flatMap,m.letters.all,true_and,
    Prod.mk.injEq]
  constructor
  · rintro (⟨a,rfl,rfl⟩|⟨a,b,rfl,rfl⟩)
    · exact ⟨_,.one a,rfl⟩
    · exact ⟨_,.two a b,rfl⟩
  · rintro ⟨q,h,rfl⟩
    cases h with
    | one x => exact .inl ⟨x,rfl,rfl⟩
    | two x y => exact .inr ⟨x,y,rfl,rfl⟩

end EH26.Geo.Words.Game.Translate.Script
