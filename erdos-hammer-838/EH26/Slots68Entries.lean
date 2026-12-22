module

public import EH26.Chain68
public import EH26.Report68
public import EH26.Slots68

/-! Generate both physical and traversal layouts from one expression table. -/

@[expose] public section
namespace EH26.Frame.Slots68
open Std Trajectory Describe60 Pass62 Report68
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open Truth67 (Expr)
open scoped Classical
variable {A B I : Type} {k d a b : Nat}

structure Rows (b a : Nat) where
  oldCommon : List (Expr a)
  oldLocal : Fin b → List (Expr a)
  common : List (Expr a)
  column : Fin b → List (Expr a)
  optionCol : Fin b → Fin b → List (Expr a)
  optionQ : Fin b → Fin b → List (Expr a)

variable (l : Block k d) (x : Matrix R k d) (h : Independent x l) (n : Nat)
  (C : Syntax60.Cert A B) (code : B → Fin b) (rows : Rows b a)
  (obs : List Nat → List (Fin b) → List (Truth64.Column (J:=Truth67.Key a) l))
  (observations : List (List B × Term × Field.Sign × Expr a)) (old : Nat → A) (f : Nat → B)

def roles (n : Nat) (back : Bool) (i : Nat) : List (Fin n) :=
  if h : i < n then [⟨pos back n i,Chain68.pos_lt _ h⟩] else []

def blocks (l : Block k d) (n : Nat) (back : Bool) (rows : Rows b a)
    (obs : List Nat → List (Fin b) → List (Truth64.Column (J:=Truth67.Key a) l)) :
    Symbols61.Blocks b (Truth67.Key a) (Fin l.length) where
  observe := obs
  common := rows.common.map (Truth67.column l (n:=n) [])
  column i c := (rows.column c).map (Truth67.column l (roles n back i))
  optionCol i c d := (rows.optionCol c d).map (Truth67.column l (roles n back i))
  optionQ i c d := (rows.optionQ c d).map (Truth67.column l (roles n back i))

def raw (c : B) :=
  rows.oldLocal (code c) ++ rows.column (code c) ++
  C.l.new.flatMap (fun d => rows.optionCol (code c) (code d) ++ rows.optionQ (code c) (code d)) ++
  List.replicate ((C.l.new.map C.layout.dim).sum - C.layout.dim c) (.empty : Expr a)

def menu : Truth67.Menu B a :=
  ⟨rows.oldCommon ++ rows.common,C.l.new.map (fun c => (c,raw C code rows c)),observations⟩

structure Shape : Prop where
  oldCommon : rows.oldCommon.length = C.recipe.oldCommon
  oldLocal : ∀ c, (rows.oldLocal (code c)).length = C.recipe.oldLocal
  common : rows.common.length = C.size
  column : ∀ c, (rows.column (code c)).length = C.layout.dim c
  optionCol : ∀ c d, (rows.optionCol (code c) (code d)).length = C.layout.dim d
  optionQ : ∀ c d, (rows.optionQ (code c) (code d)).length = C.size

variable [DecidableEq B]

theorem slots (c : B) :
    Truth67.slots (menu C code rows observations) (some c) = raw C code rows c := by
  unfold Truth67.slots menu
  have mem := C.l.allB c
  generalize C.l.new = cs at *
  induction cs with
  | nil => contradiction
  | cons y cs ih =>
    by_cases e : y = c
    · subst y; simp
    simp [e]
    simpa using ih ((List.mem_cons.mp mem).resolve_left (Ne.symm e))

end EH26.Frame.Slots68
