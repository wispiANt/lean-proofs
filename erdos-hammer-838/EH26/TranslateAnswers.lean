module

public import EH26.TranslateExams

/-! Read a finite list of field signs and one of negative-row bits.
No field or valuation operations enter the comparison procedure. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Translate.Script
open EH26.Trajectory EH26.Sweep EH26.Sweep.Scalar
open EH25.SweepOrder EH25.SweepCodes EH25.Opt
open Trajectory.VisitTree (node paths cells)
open Field.Uni (R)
variable {u : Family}

open Frame Frame.Linear Valued Valued.Menu Std
open Field (Sign)
variable {L : Type}


structure Answers where
  signs : List Sign
  rows : List Bool

def lookup {X Y : Type} (cmp : X → X → Bool) (fallback : Y) (x : X) :
    List X → List Y → Y
  | a::xs,b::ys => if cmp x a then b else lookup cmp fallback x xs ys
  | _,_ => fallback

theorem lookup_map {X Y : Type} (cmp : X → X → Bool) (eq : ∀ x y, cmp x y = true ↔ x = y)
    (fallback : Y) (x : X) (xs : List X) (h : x ∈ xs) (f : X → Y) :
    lookup cmp fallback x xs (xs.map f) = f x := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.map_cons,lookup]
    split
    next p => rw [(eq x a).mp p]
    next p => exact ih ((List.mem_cons.mp h).resolve_left (mt (eq x a).mpr p))

def judge (p : Valued.Formula) (a : Answers) :=
  p.observations.length == a.signs.length && p.menu.rows.length == a.rows.length &&
  run (fun t => lookup Field.Tree.same .zero t p.observations a.signs)
    (fun r => lookup (· == ·) false r p.menu.rows a.rows) p.menu

def check : List (Exam L) → List Answers → Bool
  | [], [] => true
  | (_,p)::es, a::as => judge p a && check es as
  | _, _ => false

theorem check_map (es : List (Exam L)) (f : Exam L → Answers) :
    check es (es.map f) = true ↔ ∀ e ∈ es, judge e.2 (f e) = true := by
  induction es with
  | nil => simp [check]
  | cons e es ih =>
    rw [List.map_cons,check,Bool.and_eq_true,ih,List.forall_mem_cons]

noncomputable section
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [Lean.Grind.OrderedRing F] [Lean.Grind.IntModule G] [LE G] [LT G] [LawfulOrderLT G]
  [IsLinearOrder G] [Lean.Grind.OrderedAdd G]

def answersFor (v : Valuation F G) (e : Env F) (xs : List G) (p : Valued.Formula) : Answers :=
  ⟨p.observations.map (signs e),p.menu.rows.map (answers (Valued.obs v e p.observations ++ xs))⟩

omit [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  [LawfulOrderLT G] [IsLinearOrder G] [Lean.Grind.OrderedAdd G] in
theorem judge_eq (v : Valuation F G) (e : Env F) (xs : List G) (p : Valued.Formula) :
    judge p (answersFor v e xs p) =
      run (signs e) (answers (Valued.obs v e p.observations ++ xs)) p.menu := by
  simp only [judge,answersFor,List.length_map,beq_self_eq_true,Bool.true_and]
  exact Valued.Menu.congr _ _ _ _ _ p.reduce
    (fun t h => lookup_map Field.Tree.same Field.Tree.same_iff _ _ _ h _)
    (fun t h => lookup_map (· == ·) (fun _ _ => beq_iff_eq) _ _ _ h _)

theorem judge_iff {v : Valuation F G} (h : Laws v) (e : Env F) (xs : List G)
    (p : Valued.Formula) :
    judge p (answersFor v e xs p) = true ↔ p.holds v e (coordinate xs) := by
  rw [judge_eq,Valued.Formula.menu_iff h]

end

end EH26.Geo.Words.Game.Translate.Script
