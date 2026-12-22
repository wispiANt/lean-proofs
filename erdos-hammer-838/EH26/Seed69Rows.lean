module

public import EH26.Seed69

/-! Clear the threshold denominator on each key and basis coordinate.
The finite equality transfers to every occurrence of the pattern. -/

@[expose] public section
namespace EH26.Frame.Seed69
open Std Lean.Grind Cert50 Trajectory Describe60 Chain65 Pass62 Report68 Truth67 Linear
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open Sweep.Scalar.Field (Sign)
open scoped Classical
set_option maxHeartbeats 1200000
variable {A B : Type} [DecidableEq A] [DecidableEq B] {a k d m n : Nat}
  (C : Syntax60.Cert A B) (l : Block k d) (x : Matrix R k d) (h : Independent x l)
  (u : Truth67.Menu B a) (v : Truth67.Menu A a) (r : Recipe A)

local notation "Col" => Truth64.Column (J:=Truth67.Key a) l

def same (m : Nat) (gs : List Col) (e : Expr a) (p : Threshold) :=
  let lhs := Sweep.Flags.mul (p.1+1 : Nat) (column l (List.finRange m) e)
  let rhs := Pivot54.combine gs p.2
  (keys a m).all fun j => (List.finRange l.length).all fun i => lhs j i == rhs j i

def rows (m : Nat) (gs : List Col) :
    Marks (Expr a) → Marks Threshold → Bool
  | [],[] => true
  | p::ps,q::qs => p.1 == q.1 && same l m gs p.2 q.2 && rows m gs ps qs
  | _,_ => false

end EH26.Frame.Seed69
