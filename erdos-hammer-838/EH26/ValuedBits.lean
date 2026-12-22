module

public import EH26.ValuedTables

/-! Compile an arbitrary truth table on a finite order-and-color
pattern into first-order word syntax. Repeated lookups are allowed. -/

@[expose] public section
namespace EH26.Valued.Indexed
open EH25.SweepCodes
variable {C I : Type}

abbrev Word (C : Type) := Sweep.Formula C

def literal (b : Bool) : Word C :=
  let f := Sweep.Formula.both (.eq 0 0) (.neg (.eq 0 0))
  if b then .neg f else f

def bits [DecidableEq C] [LT I] [DecidableLT I] (cs : List C) (c : I → C)
    (xs : List I) : List Bool :=
  xs.flatMap fun x => cs.map (fun a => decide (c x = a)) ++ xs.map (fun y => decide (x < y))

variable {n : Nat} (c : Nat → C) (σ : Nat → Nat)
open scoped Classical

theorem literal_iff (b : Bool) :
    (literal b).holds n c σ ↔ b = true := by
  cases b <;> simp [literal,Sweep.Formula.holds]

def Agrees (m : Nat) (ρ : Nat → Fin n) (σ : Nat → Nat) := ∀ i, σ (m-i) = (ρ i).val

end EH26.Valued.Indexed
