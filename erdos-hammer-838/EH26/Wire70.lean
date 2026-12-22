module

public import EH26.Answer70
public import EH26.Expr70

/-! A numeric code for a list of answered passes over one nonempty
matrix shape. The independent block itself may be empty. -/

@[expose] public section
namespace EH26.Frame.Wire70
open Cert64 Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum.Code
open Codec (nat)
open Truth67 (Expr)
variable (a : Nat)
abbrev Lines (a : Nat) := List (Expr (a+1))
abbrev StepData := (Nat × Nat) × (Nat × List Nat) × Answer
abbrev Slots := (Lines a × List (Lines a)) × (Lines a × List (Lines a))
abbrev Options := List (List (Lines a)) × List (List (Lines a))
abbrev Pass := (StepData × Slots a) × Options a × Run70.Observations Nat (a+1)

def steps : Codec StepData :=
  (nat.pair nat).pair ((nat.pair nat.lists).pair Answer70.answers)

def passes : Codec (Pass a) :=
  let e := Expr70.expr a
  let line := e.lists
  let pair := line.pair line.lists
  let opts := line.lists.lists
  let obs := (nat.lists.pair (Probe.terms.pair (Answer70.signs.pair e))).lists
  (steps.pair (pair.pair pair)).pair ((opts.pair opts).pair obs)

def input (p : Pass a) : Run70.Input (a+1) :=
  let (((⟨alphabet,old⟩,⟨width,arities⟩,ans),⟨oldC,oldL⟩,⟨common,col⟩),⟨alt,aux⟩,obs) := p
  ⟨⟨alphabet,old,width,arities,.inl ans⟩,oldC,oldL,common,col,alt,aux,obs⟩

abbrev Packet := ((k : Nat) × (d : Nat) ×
  (R.Enum.Block (k+1) (d+1) × Nat)) × ((w : Nat) × List (Pass w))

def base (p : Packet) : Base :=
  ⟨p.1.1+1,p.1.2.1+1,p.1.2.2.2,.truth true,[p.1.2.2.1],[],[]⟩

end EH26.Frame.Wire70
