module

public import EH26.TranslateAnswers

/-! For a fixed coherent profile, one representative of each ordered
color pattern supplies all answers. Extra group inputs may be natural
values of graph-definable field coordinates on that pattern. -/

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
  [Lean.Grind.OrderedRing F] {s : Trajectory.Schedule L} {T : EndTest L}
  {c : Index → L} {t : Index → Tape F}

abbrev Selection (c : Index → L) (w : List L) :=
  {xs : List Index // Increasing xs ∧ xs.map c = w}

def sample (h : Index.painted c) (w : List L) : Selection c w :=
  ⟨(Index.word h w).choose,(Index.word h w).choose_spec⟩

def env (c : Index → L) (t : Index → Tape F) (w : List L) (x : Selection c w) :=
  Trajectory.read (x.val.map t)

abbrev Extra (c : Index → L) (F : Type) := (e : Exam L) → List (Selection c e.1 → F)

def aux (fs : Extra c F) (e : Exam L) (x : Selection c e.1) :=
  extra (Natural.value F) (fs e) x

def report (h : Index.painted c) (t : Index → Tape F) (fs : Extra c F) (e : Exam L) :=
  let x := sample h e.1
  answersFor (Natural.value F) (env c t e.1 x) (aux fs e x) e.2

theorem report_iff (h : Index.painted c) (k : Laws (Natural.value F)) (pr : Profile s T c t)
    (es : List (Exam L)) (fs : Extra c F)
    (g : ∀ e ∈ es, ∀ f ∈ fs e, Graph (env c t e.1) f) :
    check es (es.map (report h t fs)) = true ↔
      ∀ e ∈ es, ∀ x : Selection c e.1,
        e.2.holds (Natural.value F) (env c t e.1 x) (coordinate (aux fs e x)) := by
  rw [check_map]
  apply forall_congr'; intro e
  apply forall_congr'; intro m
  have uniform : Uniform (env c t e.1) := fun x y =>
    pr.indiscernible x.property.1 y.property.1 (x.property.2.trans y.property.2.symm)
  constructor
  · intro a x
    unfold report at a
    dsimp only at a
    rw [judge_eq] at a
    exact (representative k uniform (fs e) (g e m) (sample h e.1) x e.2).mp a
  · intro a
    exact (judge_iff k _ _ _).mpr (a (sample h e.1))

end EH26.Geo.Words.Game.Translate.Script
