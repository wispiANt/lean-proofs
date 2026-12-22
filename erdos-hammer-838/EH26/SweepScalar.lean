module

public import EH25.SweepReduction

/-! A finite ordered-ring language for the losing-length search. Integer
constants, polynomial terms, Boolean operations and existential blocks.
A block binds a finite matrix. Variables are de Bruijn depth, row, column.
Unused or out-of-range entries are zero by convention. -/

@[expose] public section
namespace EH26.Sweep.Scalar

structure Ops (F : Type) where
  int : Int → F
  add : F → F → F
  mul : F → F → F
  lt : F → F → Prop

abbrev Vec (F : Type) (d : Nat) := Fin d → F
abbrev Matrix (F : Type) (k d : Nat) := Fin k → Vec F d
abbrev Env (F : Type) := Nat → Nat → Nat → F

variable {F : Type} (o : Ops F) {k d : Nat}

def empty : Env F := fun _ _ _ => o.int 0

def extend (M : Matrix F k d) (e : Env F) : Env F
  | 0, i, j => if hi : i < k then
      if hj : j < d then M ⟨i,hi⟩ ⟨j,hj⟩ else o.int 0
    else o.int 0
  | l+1, i, j => e l i j

inductive Term where
  | int (a : Int)
  | var (depth row col : Nat)
  | add (a b : Term)
  | mul (a b : Term)

namespace Term

def eval (e : Env F) : Term → F
  | int a => o.int a
  | var l i j => e l i j
  | add a b => o.add (eval e a) (eval e b)
  | mul a b => o.mul (eval e a) (eval e b)

def up : Term → Term
  | int a => int a
  | var l i j => var (l+1) i j
  | add a b => add a.up b.up
  | mul a b => mul a.up b.up

@[simp] theorem up_eval (M : Matrix F k d) (e : Env F) (t : Term) :
    eval o (extend o M e) t.up = eval o e t := by
  induction t <;> simp_all [eval,up,extend]

def fresh (d : Nat) (i : Nat) : Vec Term d := fun j => var 0 i j

def values (e : Env F) (v : Vec Term d) : Vec F d := fun j => eval o e (v j)

end Term

inductive Sentence where
  | truth (b : Bool)
  | equal (a b : Term)
  | less (a b : Term)
  | neg (p : Sentence)
  | both (p q : Sentence)
  | ex (rows cols : Nat) (p : Sentence)

namespace Sentence

def holds (e : Env F) : Sentence → Prop
  | truth b => b = true
  | equal a b => a.eval o e = b.eval o e
  | less a b => o.lt (a.eval o e) (b.eval o e)
  | neg p => ¬ holds e p
  | both p q => holds e p ∧ holds e q
  | ex k d p => ∃ M : Matrix F k d, holds (extend o M e) p

def all {A : Type} (l : List A) (f : A → Sentence) :=
  l.foldr (fun a p => both (f a) p) (truth true)

theorem all_iff {A : Type} (l : List A) (f : A → Sentence) (e : Env F) :
    (all l f).holds o e ↔ ∀ a ∈ l, (f a).holds o e := by
  induction l with
  | nil => simp [all,holds]
  | cons a l ih =>
    change (both (f a) (all l f)).holds o e ↔ _
    simp [holds,ih]

theorem one_row (d : Nat) (p : Sentence) (e : Env F) :
    (ex 1 d p).holds o e ↔ ∃ x : Vec F d, p.holds o (extend o (k := 1) (fun _ => x) e) := by
  constructor
  · rintro ⟨M,h⟩
    have eq : (fun _ : Fin 1 => M 0) = M := by
      funext i
      rw [show i = 0 by omega]
    exact ⟨M 0,eq.symm ▸ h⟩
  · exact fun ⟨x,h⟩ => ⟨fun _ => x,h⟩

end Sentence

/-- An ordered-ring sentence procedure, e.g. by real closed field
elimination. This interface is independent of games and sweep lengths. -/
structure Decider (o : Ops F) where
  check : Sentence → Bool
  correct : ∀ p, check p = true ↔ p.holds o (empty o)

end EH26.Sweep.Scalar
