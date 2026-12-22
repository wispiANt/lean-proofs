module

public import EH26.TranslateRepresent

/-! Concrete terminal reduction. All unary and binary requirements
become a finite list of accepted answer sheets on representatives.
Typing and the projection comparisons remain universal. -/

@[expose] public section
noncomputable section
namespace EH26.Geo.Words.Game.Translate.Script
open EH26.Trajectory EH26.Sweep EH26.Sweep.Scalar
open EH25.SweepOrder EH25.SweepCodes EH25.Opt
open Trajectory.VisitTree (node paths cells)
open Field.Uni (R)
variable {u : Family}

open Frame Frame.Linear Valued Valued.Menu Std
open Field (Sign)
variable {L : Type}

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [Lean.Grind.OrderedRing F] {c : Index → L} {t : Index → Tape F}
  {U : Ultra Trials}

def noneExtra (c : Index → L) (F : Type) : Extra c F := fun _ => []

theorem Machine.terminal_iff (m : Machine u L) (a : OptionTable u)
    (h : Index.painted c) (k : Laws (Natural.value F)) :
    Profile m.schedule (m.Test a) c t ↔
      Profile m.schedule (fun _ _ => False) c t ∧
      check (m.exams a) ((m.exams a).map (report h t (noneExtra c F))) = true := by
  constructor
  · intro pr
    refine ⟨⟨pr.typed,fun _ _ _ z => False.elim z,pr.coherent⟩,
      (report_iff h k pr _ _ (by simp [noneExtra])).mpr ?_⟩
    rintro ⟨w,p⟩ e x
    obtain ⟨q,b,rfl⟩ := (m.exams_iff a w p).mp e
    exact pr.tests x.val x.property.1 q (by rw [x.property.2]; exact b)
  · rintro ⟨pr,ok⟩
    have all := (report_iff h k pr (m.exams a) (noneExtra c F) (by simp [noneExtra])).mp ok
    refine ⟨pr.typed,?_,pr.coherent⟩
    intro xs inc p b
    exact all (xs.map c,.pure p) ((m.exams_iff a _ _).mpr ⟨p,b,rfl⟩) ⟨xs,inc,rfl⟩

def Output.sheets (o : Output u) (a : OptionTable u) (U : Ultra Trials) :=
  ∃ c : Index → o.Color, ∃ h : Index.painted c,
    ∃ t : Index → Tape (U.Power R),
    Profile o.machine.schedule (fun _ _ => False) c t ∧
    let es := o.machine.exams a
    check es (es.map (report h t (noneExtra c (U.Power R)))) = true

theorem sheets_iff (h : Fine U) (a : OptionTable u) :
    (compile a).sheets a U ↔ (spec u).sweepWin (nodes u) a := by
  rw [← winning_iff]
  let m := (compile a).machine
  constructor
  · rintro ⟨c,dense,t,pr,ok⟩
    have q : Profile m.schedule (m.Test a) c t :=
      (m.terminal_iff a dense (Valued.first U h.tall)).mpr ⟨pr,ok⟩
    exact (all_lengths (m.checklist a)).mpr (q.ultra (m.checklist a) dense)
  · intro win
    obtain ⟨c,dense⟩ := Index.colored m.schedule
    obtain ⟨t,pr,k,_⟩ := Valued.unbounded_menu win h c
    exact ⟨c,dense,t,(m.terminal_iff a dense k).mp pr⟩

end EH26.Geo.Words.Game.Translate.Script
