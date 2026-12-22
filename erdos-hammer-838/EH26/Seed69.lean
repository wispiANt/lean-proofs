module

public import EH26.Marks68Check

/-! Seed observations in physical order. The initial recipe has zero
values, so its check can be made before choosing a word length or a basis. -/

@[expose] public section
namespace EH26.Frame.Seed69
open Std Cert50 Trajectory Describe60 Chain65 Pass62 Report68
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
variable {A B : Type} [DecidableEq B] {a k d : Nat}
  (C : Syntax60.Cert A B) (l : Block k d) (x : Matrix R k d) (h : Independent x l)
  (u : Truth67.Menu B a) (T : Tests) (n : Nat)

def empty : Truth67.Expr a → Bool
  | .empty => true
  | .sum p q => empty p && empty q
  | _ => false

def checkTable (r : Round A B) (T : Tests) :=
  (T.map Prod.fst).all fun i => (Lead52.patterns r.old i).all fun cs =>
    (Marks68.observations u T (cs.map r.extend)).all fun p => empty p.2

def check := checkTable u C.l C.tests

end EH26.Frame.Seed69
