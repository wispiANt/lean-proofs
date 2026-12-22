module

public import EH26.TranslateValued

/-! Finite enumeration of accepted answer sheets. An accepted sheet
is only a candidate until it can be realized coherently. -/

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


def vectors {X : Type} (xs : List X) : Nat → List (List X)
  | 0 => [[]]
  | n+1 => xs.flatMap fun x => (vectors xs n).map (x :: ·)

theorem vectors_iff {X : Type} (xs : List X) (full : ∀ x, x ∈ xs) (n : Nat) (ys : List X) :
    ys ∈ vectors xs n ↔ ys.length = n := by
  induction n generalizing ys with
  | zero => simp [vectors]
  | succ n ih =>
    cases ys with
    | nil => simp [vectors]
    | cons a ys => simp [vectors,ih,full]

def choicesFor (p : Valued.Formula) : List Answers :=
  let ss := vectors [Sign.neg,.zero,.pos] p.observations.length
  let rs := vectors [false,true] p.menu.rows.length
  (ss.flatMap fun s => rs.map fun r => Answers.mk s r).filter (judge p)

theorem choices_iff (p : Valued.Formula) (a : Answers) :
    a ∈ choicesFor p ↔ judge p a = true := by
  rw [choicesFor,List.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have e := h
  simp only [judge,Bool.and_eq_true,beq_iff_eq] at e
  exact List.mem_flatMap.mpr ⟨a.signs,(vectors_iff _ (by intro i; cases i <;> simp) _ _).mpr
    e.1.1.symm,List.mem_map.mpr ⟨a.rows,(vectors_iff _ (by intro i; cases i <;> simp) _ _).mpr
      e.1.2.symm,rfl⟩⟩

def candidates : List (Exam L) → List (List Answers)
  | [] => [[]]
  | (_,p)::es => (choicesFor p).flatMap fun a => (candidates es).map (a :: ·)

theorem candidates_iff (es : List (Exam L)) (xs : List Answers) :
    xs ∈ candidates es ↔ check es xs = true := by
  induction es generalizing xs with
  | nil => cases xs <;> simp [candidates,check]
  | cons e es ih =>
    cases xs with
    | nil => simp [candidates,check]
    | cons a xs => simp [candidates,check,choices_iff,ih]

abbrev Proposal (u : Family) := OptionTable u × List Answers

def proposals (u : Family) : List (Proposal u) :=
  (alternatives u).flatMap fun a =>
    (candidates ((compile a).machine.exams a)).map (Prod.mk a)

theorem proposals_iff (a : OptionTable u) (xs : List Answers) :
    (a,xs) ∈ proposals u ↔ a ∈ alternatives u ∧ check ((compile a).machine.exams a) xs = true := by
  simp only [proposals,List.mem_flatMap,List.mem_map,Prod.mk.injEq,candidates_iff]
  constructor
  · rintro ⟨b,m,ys,k,rfl,rfl⟩; exact ⟨m,k⟩
  · rintro ⟨m,k⟩; exact ⟨a,m,xs,k,rfl,rfl⟩

end EH26.Geo.Words.Game.Translate.Script
