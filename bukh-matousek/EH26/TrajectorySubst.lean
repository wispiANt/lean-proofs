module

public import EH26.TrajectoryReplay

@[expose] public section

/-! Substitution at all free coordinates of a scalar formula. New
matrix binders lift the substitution and leave bound variables intact. -/
noncomputable section
namespace EH26.Trajectory
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni EH25.SweepOnline

namespace Subst
variable {F : Type} [Lean.Grind.Field F] [LT F]

def term (f : Env Term) : Term → Term
  | .int a => .int a
  | .var l i j => f l i j
  | .add a b => .add (term f a) (term f b)
  | .mul a b => .mul (term f a) (term f b)

def lift (f : Env Term) : Env Term
  | 0,i,j => .var 0 i j
  | l+1,i,j => (f l i j).up

def apply (f : Env Term) : Sentence → Sentence
  | .truth b => .truth b
  | .equal a b => .equal (term f a) (term f b)
  | .less a b => .less (term f a) (term f b)
  | .neg p => .neg (apply f p)
  | .both p q => .both (apply f p) (apply f q)
  | .ex k d p => .ex k d (apply (lift f) p)

def Realizes (f : Env Term) (e e' : Env F) :=
  ∀ d i j, (f d i j).eval (ops F) e = e' d i j

variable {f : Env Term} {e e' : Env F}

theorem eval (h : Realizes f e e') (x : Term) :
    (term f x).eval (ops F) e = x.eval (ops F) e' := by
  induction x <;> simp_all only [term,Term.eval,Realizes]

theorem extend_ok (h : Realizes f e e') {k d} (z : Matrix F k d) :
    Realizes (lift f) (extend (ops F) z e) (extend (ops F) z e') := by
  intro l i j
  cases l with
  | zero => rfl
  | succ l => exact (Term.up_eval _ z e _).trans (h l i j)

theorem holds (h : Realizes f e e') (p : Sentence) :
    (apply f p).holds (ops F) e ↔ p.holds (ops F) e' := by
  induction p generalizing f e e' with
  | truth => rfl
  | equal | less => simp only [apply,Sentence.holds,eval h]
  | neg _ ih => exact not_congr (ih h)
  | both _ _ k l => exact and_congr (k h) (l h)
  | ex _ _ _ ih => exact exists_congr fun z => ih (extend_ok h z)

def flip (back : Bool) (n : Nat) : Env Term := fun l i j =>
  if back then if i < n then .var l (n-1-i) j else .int 0 else .var l i j

theorem zero : (ops F).int 0 = 0 := Lean.Grind.Ring.intCast_zero

theorem orient_ok (back : Bool) (xs : List (Tape F)) :
    Realizes (flip back xs.length) (read xs) (read (orient back xs)) := by
  intro d i j
  cases back with
  | false => rfl
  | true =>
    by_cases h : i < xs.length
    · simp only [flip,ite_true,ite_eq_left h,Term.eval,read,orient]
      have t : xs.length - (i+1) < xs.length := by omega
      simp [h,List.getElem?_eq_getElem t,show xs.length - 1 - i = xs.length - (i+1) by omega]
    · simp [flip,h,Term.eval,zero,read,orient]

def shift : Env Term
  | 0,_,_ => .int 0
  | l+1,i,j => .var l i j

theorem shift_ok (xs : List (Tape F)) :
    Realizes shift (read xs) (read (xs.map (push (fun _ => 0)))) := by
  intro l i j
  simp only [read,List.getElem?_map]
  cases l <;> cases k : xs[i]? <;> simp [shift,Term.eval,zero,push,read,k]

def change (n : Nat) : Env Term := fun l i j =>
  if l = 0 ∧ i = n then .var 0 0 j else .var (l+1) i j

theorem update_ok (ps : List (Tape F)) (a : Tape F) (fs : List (Tape F))
    {d : Nat} (z : Vec F d) :
    Realizes (change ps.length)
      (extend (ops F) (k:=1) (fun _ => z) (read (ps ++ a::fs)))
      (read (ps ++ push (pad z) (tail a)::fs)) := by
  intro l i j
  by_cases m : i < ps.length
  · simp [change,Nat.ne_of_lt m,Term.eval,extend,read,List.getElem?_append_left m]
  have t := Nat.le_of_not_lt m
  by_cases e : i = ps.length
  · subst i
    cases l <;> simp [change,Term.eval,read,extend,push,pad,tail,zero]
  have k : i - ps.length = (i - ps.length - 1) + 1 := by omega
  simp [change,e,Term.eval,extend,read,List.getElem?_append_right t]
  rw [k]
  rfl

end Subst
end EH26.Trajectory
