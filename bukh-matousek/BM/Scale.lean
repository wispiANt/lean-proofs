module

public import BM.Statement
public import BM.Linear

@[expose] public section

/-! One common vector and a sequence of repeated vectors, all in a
divisible ordered abelian group. Rows have implicit zero padding. -/
namespace BM.Scale
open Std Lean.Grind EH26.Frame.Linear EH26.Sweep.Scalar.Field
open scoped Classical

variable {G : Type} [IntModule G] [LT G]

noncomputable def sgn (a : G) : Sign :=
  if a < 0 then .neg else if a = 0 then .zero else .pos

def Test.val (t : Test) (y : List G) (zs : List (List G)) :=
  dot t.common y + (t.each.zipWith dot zs).sum

def Test.ok (t : Test) (y : List G) (zs : List (List G)) :=
  sgn (t.val y zs) = t.sign

def Test.holds (t : Test) (y : List G) (xs : List (List G)) :=
  ∀ zs : List (List G), zs.Sublist xs → zs.length = t.each.length → t.ok y zs

def Feasible (G : Type) [IntModule G] [LT G] (d k : Nat) (ts : List Test) (n : Nat) :=
  ∃ (y : List G) (xs : List (List G)), y.length = d ∧ xs.length = n ∧
    (∀ x ∈ xs, x.length = k) ∧ ∀ t ∈ ts, t.holds y xs
end BM.Scale
