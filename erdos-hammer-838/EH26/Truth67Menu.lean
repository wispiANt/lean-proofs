module

public import EH26.Truth67

/-! A finite table of slot expressions and observations. Reading at physical
ranks and generating local charts use the same table, including fallback
on missing observations and suppression of the zero sign. -/

@[expose] public section
namespace EH26.Frame.Truth67
open Std Lean.Grind Cert50 Describe60 Valued.Indexed.Flat
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open Sweep.Scalar.Field (Sign Tree)
variable {k d a n : Nat} {C : Type} [DecidableEq C]

structure Menu (C : Type) (a : Nat) where
  common : List (Expr a)
  sites : List (C × List (Expr a))
  observations : List (List C × Term × Sign × Expr a)

variable (l : Block k d) (x : Matrix R k d) (h : Independent x l)
  (u : Menu C a) (cs : List C)

def slots (c : Option C) : List (Expr a) :=
  ((u.sites.find? fun v => some v.1 == c).map Prod.snd).getD []

def observe (t : Term) : Sign × Expr a :=
  match u.observations.find? (fun v => v.1 == cs && Tree.same v.2.1 t) with
  | none => (.zero,.empty)
  | some v => if v.2.2.1 = .zero then (.zero,.empty) else v.2.2

end EH26.Frame.Truth67
