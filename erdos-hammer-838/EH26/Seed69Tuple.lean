module

public import EH26.Seed69Rows

@[expose] public section
namespace EH26.Frame.Seed69
open Std Lean.Grind Cert50 Trajectory Describe60 Chain65 Pass62 Report68 Truth67 Linear
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open Sweep.Scalar.Field (Sign)
open scoped Classical
set_option maxHeartbeats 800000
variable {A B : Type} [DecidableEq A] [DecidableEq B] {a k d m n : Nat}
  (C : Syntax60.Cert A B) (l : Block k d) (x : Matrix R k d) (h : Independent x l)
  (u : Truth67.Menu B a) (v : Truth67.Menu A a) (r : Recipe A)
local notation "M" => Formal Nat R

variable (div : Divisible M) (f : Fin m → Fin n) (inc : ∀ i j, i < j → f i < f j)

def cols (m : Nat) (cs : List A) :=
  v.common.map (column l (n:=m) []) ++ (List.finRange m).flatMap fun i =>
    (Truth67.slots v cs[i.val]?).map (column l [i])

def test (m : Nat) (cs : List A) := rows l m (cols l v m cs)
  (Marks68.observations u C.tests (cs.map C.l.extend)) (r.table cs)

def checkRows (support : List Nat) :=
  (C.tests.map Prod.fst ++ support).all fun i =>
    (Lead52.patterns C.l.old i).all (test C l u v r i)

theorem allRows (support : List Nat)
    (bound : ∀ cs, cs.length ∉ support → r.table cs = [])
    (ok : checkRows C l u v r support = true) (cs : List A) :
    test C l u v r cs.length cs = true := by
  by_cases mem : cs.length ∈ C.tests.map Prod.fst ++ support
  · exact List.all_eq_true.mp (List.all_eq_true.mp ok _ mem) cs
      (Lead52.listed cs C.l.old C.l.allA)
  simp only [List.mem_append,_root_.not_or] at mem
  simp [test,Marks68.observations,Marks68.absent _ _ mem.1,bound cs mem.2,rows]

end EH26.Frame.Seed69
