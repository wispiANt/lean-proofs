module

public import EH26.Round55
public import EH26.Search58Map

/-! Executable rank and color dispatch combinators for the answered sweep. -/

@[expose] public section
namespace EH26.Frame.Search58
open Valued.Indexed Search57
variable {C X : Type}

def fields : Nat → Raw C → Raw C
  | 0,p => p
  | n+1,p => .scalar .field (fields n p)

def every (f : X → Raw C) : List X → Raw C
  | [] => .literal true
  | x::xs => .both (f x) (every f xs)

def whenColor (k : Nat) (f : C → Bool) (p : Raw C) : Raw C :=
  .neg (.both (.guard (.paint fun xs => match xs with
    | [b] => f b
    | _ => false) [k]) (.neg p))

def dispatch [DecidableEq C] (bs : List C) (k : Nat) (f : C → Raw C) :=
  every (fun b => whenColor k (fun t => decide (t = b)) (f b)) bs

def restrict (back pred : Bool) (n : Nat) : Raw C :=
  let test := fun j => Source.guard (Guard.earlier (C:=C) back) [j,n+1]
  .both (if pred then test 0 else .literal true)
    (every (fun j => test (j+1)) (List.range n))

def moves (back : Bool) (cap : Nat) (p : Bool → Nat → Raw C) :=
  every (fun pred => every (fun n =>
    .neg (.block (n+1) (.both (restrict back pred n) (.neg (p pred n)))))
    (List.range (cap+1))) [false,true]

theorem fields_eq (n : Nat) (p : Raw C) :
    forget (fields n p) = Sweep53.fields n (forget p) := by
  induction n <;> simp_all only [fields,Sweep53.fields,forget]

theorem every_eq (f : X → Raw C) (xs : List X) :
    forget (every f xs) = Rank54.allOf (fun x => forget (f x)) xs := by
  induction xs <;> simp_all only [every,Rank54.allOf,forget]

theorem when_eq (k : Nat) (P : C → Prop) [DecidablePred P] (p : Raw C) :
    forget (whenColor k (fun b => decide (P b)) p) =
      Dispatch55.whenAt k P (forget p) := by
  unfold whenColor Dispatch55.whenAt
  simp only [forget]
  congr 4
  funext xs
  apply propext
  match xs with
  | [] | [(_, _)] | _::_::_ => simp [Guard.meaning,and_assoc]

theorem dispatch_eq [DecidableEq C] (bs : List C) (k : Nat) (f : C → Raw C) :
    forget (dispatch bs k f) = Dispatch55.dispatch bs k (fun b => forget (f b)) := by
  unfold dispatch Dispatch55.dispatch
  rw [every_eq]
  apply congrArg (fun g => Rank54.allOf g bs)
  funext b
  exact when_eq k (fun t => t = b) _

theorem restrict_eq (back pred : Bool) (n : Nat) :
    forget (restrict (C:=C) back pred n) = Rank54.restrict back pred n := by
  cases pred <;> simp [restrict,Rank54.restrict,forget,every_eq,Guard.meaning]

theorem moves_eq (back : Bool) (cap : Nat) (p : Bool → Nat → Raw C) :
    forget (moves back cap p) = Rank54.moves back cap (fun b n => forget (p b n)) := by
  simp only [moves,Rank54.moves,Rank54.visit,every_eq,forget,restrict_eq]

/-- Convert the guard-free common clauses. The specialization below proves
that the fallback branch is unreachable for the actual sweep. -/
def plain : Word53.Source C → Raw C
  | .literal b => .literal b
  | .guard _ _ => .literal false
  | .atom k is q => .atom k is q
  | .neg p => .neg (plain p)
  | .both p q => .both (plain p) (plain q)
  | .block k p => .block k (plain p)
  | .scalar k p => .scalar k (plain p)

theorem plain_fields (n : Nat) (p : Word53.Source C) :
    plain (Sweep53.fields n p) = fields n (plain p) := by
  induction n <;> simp_all only [plain,Sweep53.fields,fields]

theorem rank_fields (n : Nat) (p : Word53.Source C) :
    Combined55.ranked (Sweep53.fields n p) = Sweep53.fields n (Combined55.ranked p) := by
  induction n <;> simp_all only [Combined55.ranked,Sweep53.fields]

end EH26.Frame.Search58
