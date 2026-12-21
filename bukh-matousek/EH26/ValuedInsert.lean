module

public import BM.Statement
public import EH26.ValuedBox

@[expose] public section

/-! Insert two scalar representatives after the first d field blocks. -/
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

open Trajectory

def Agrees (d : Nat) (e f : Env F) :=
  ∀ k, f (if k < d then k else k+2) = e k

variable {d : Nat} {e f : Env F}

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem shift_eq (h : Agrees d e f) (a : Term) :
    (shift d a).eval (ops F) f = a.eval (ops F) e := by
  induction a with
  | var => rw [shift,Term.eval,h]; rfl
  | _ => simp_all only [shift,Term.eval]

theorem insert_eq (h : Agrees d e f) (p : Sentence) :
    (insert d p).holds (ops F) f ↔ p.holds (ops F) e := by
  induction p generalizing d e f with
  | truth => rfl
  | equal | less => simp only [insert,Sentence.holds,shift_eq h]
  | neg _ ih => exact not_congr (ih h)
  | both _ _ ih jh => exact and_congr (ih h) (jh h)
  | ex _ _ _ ih =>
    apply exists_congr
    intro M
    apply ih
    intro k
    cases k with
    | zero => rw [ite_eq_left (Nat.zero_lt_succ d)]; rfl
    | succ k =>
      specialize h k
      by_cases a : k < d
      · simp only [ite_eq_left a] at h
        rw [ite_eq_left (show k+1 < d+1 by omega)]
        exact h
      · simp only [ite_eq_right a] at h
        rw [ite_eq_right (show ¬k+1 < d+1 by omega)]
        exact h

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem agrees (e : Env F) (x r s : F) :
    Agrees 1 (adj e x) (adj (adj (adj e r) s) x) := by
  intro k
  cases k <;> rfl

theorem addBox_iff (e : Env F) (x r s : F) (p : Sentence) (t : Term) (ps : 0 < s) :
    (addBox p t).holds (ops F) (adj (adj (adj e r) s) x) ↔
      p.holds (ops F) (adj e x) ∧ Box (t.eval (ops F) (adj e x)) r s := by
  have hs : (Term.var 1 0 0).eval (ops F) (adj (adj (adj e r) s) x) = s :=
    adj_eval (adj e r) s
  have hr : (Term.var 2 0 0).eval (ops F) (adj (adj (adj e r) s) x) = r :=
    adj_eval e r
  rw [addBox,Sentence.holds,insert_eq (agrees e x r s),box_eq _ _ _ _ (by rwa [hs]),
    shift_eq (agrees e x r s),hr,hs]

end EH26.Valued
