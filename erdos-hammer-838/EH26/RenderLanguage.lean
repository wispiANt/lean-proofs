module

public import EH26.RenderNames

/-! The equality-free fragment admits an exact passage from names to
their quotient. The binders use the same matrix convention as Scalar. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Render
open EH26.Sweep.Scalar

inductive Form where
  | truth (v : Bool)
  | lt (a b : Term)
  | neg (p : Form)
  | both (p q : Form)
  | ex (k d : Nat) (p : Form)

namespace Form

def compile : Form → Sentence
  | truth v => .truth v
  | lt a b => .less a b
  | neg p => .neg p.compile
  | both p q => .both p.compile q.compile
  | ex k d p => .ex k d p.compile

def eval (e : Env Name) (p : Form) := p.compile.holds ops e

variable (e : Env Name)

theorem truth_iff (v) : (truth v).eval e ↔ v = true := Iff.rfl
theorem neg_iff (p) : (neg p).eval e ↔ ¬ p.eval e := Iff.rfl
theorem both_iff (p q) : (both p q).eval e ↔ p.eval e ∧ q.eval e := Iff.rfl
theorem lt_iff (a b) : (lt a b).eval e ↔
    RealPlane.Pos fun n => (b.eval ops e).val n - (a.eval ops e).val n := Iff.rfl
theorem ex_iff (k d p) : (ex k d p).eval e ↔ ∃ M : Matrix Name k d,
    p.eval (EH26.Sweep.Scalar.extend ops M e) := Iff.rfl

def all {α : Type} (xs : List α) (f : α → Form) :=
  xs.foldr (fun x p => both (f x) p) (truth true)

theorem all_iff {α : Type} (xs : List α) (f : α → Form) :
    (all xs f).eval e ↔ ∀ x ∈ xs, (f x).eval e := by
  induction xs with
  | nil => simp [all,truth_iff]
  | cons x xs ih =>
    change (both (f x) (all xs f)).eval e ↔ _
    simp [both_iff,ih]

def guard (P : Prop) [Decidable P] (p : Form) := if P then p else truth true

theorem guard_iff (P : Prop) [Decidable P] (p : Form) :
    (guard P p).eval e ↔ (P → p.eval e) := by
  by_cases h : P <;> simp [guard,h,truth_iff]

end Form

abbrev XY (α : Type) := α × α
abbrev Tri (α : Type) := XY α × XY α × XY α

def mapXY {α β : Type} (f : α → β) (p : XY α) : XY β := (f p.1,f p.2)
def mapTri {α β : Type} (f : α → β) (U : Tri α) : Tri β :=
  (mapXY f U.1,mapXY f U.2.1,mapXY f U.2.2)

open RealPlane
def pt (z : XY Name) : Pt := ⟨fun i => ⟨z.1.val i,z.2.val i⟩,z.1.property,z.2.property⟩
def tri (z : Tri Name) : Triangle := ⟨pt z.1,pt z.2.1,pt z.2.2⟩

def name (p : Pt) : XY Name := (⟨_,p.cx⟩,⟨_,p.cy⟩)

@[simp] theorem pt_name (p : Pt) : pt (name p) = p := rfl

def atXY (e : Env Name) := mapXY (Term.eval ops e)
def atTri (e : Env Name) := mapTri (Term.eval ops e)

def diff (x y : Term) := x.add (.mul (.int (-1)) y)
def pos (x : Term) := Form.lt (.int 0) x

theorem diff_val (e : Env Name) (a b : Term) (n : Nat) :
    ((diff a b).eval ops e).val n = (a.eval ops e).val n - (b.eval ops e).val n := by
  change _ + ((-1:Int) : Rat) * _ = _
  grind

theorem pos_iff (e : Env Name) (a : Term) :
    (pos a).eval e ↔ Pos (a.eval ops e).val := by
  rw [pos,Form.lt_iff]
  have z : ((Term.int 0).eval ops e).val = fun _ => 0 := by
    funext n
    change ((0:Int) : Rat) = 0
    grind
  simp only [z,show ∀ x : Rat, x-0 = x by intro x; grind]

end EH26.Geo.Words.Game.Render
