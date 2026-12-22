module

public import EH26.OrderWire71
public import EH26.Wire70

@[expose] public section
namespace EH26.Frame.Wire72
open Cert64 Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum.Code
open Codec (nat)
open Wire70 (Pass passes)

structure Private (a : Nat) where
  back : Bool
  width : Nat
  row : Run70.Input a
  ans : Answer

structure Stage (a : Nat) where
  row : Run70.Input a
  ans : Answer
  aux : Option (Private a)

def steps {a : Nat} (vs : List (Stage a)) : List Step :=
  vs.flatMap fun v => v.row.step :: v.aux.toList.map (fun w => w.row.step)

def opt {α : Type} (c : Codec α) : Codec (Option α) :=
  c.lists.image List.head? (by
    intro x
    cases x with
    | none => exact ⟨[],rfl⟩
    | some v => exact ⟨[v],rfl⟩)

def bit : Codec Bool :=
  nat.image (· == 1) (by intro b; cases b; exact ⟨0,rfl⟩; exact ⟨1,rfl⟩)

abbrev Raw (a : Nat) := Pass a × Option (Bool × Nat × Pass a)
abbrev Packet := ((k : Nat) × (d : Nat) ×
  (R.Enum.Block (k+1) (d+1) × Nat)) × ((w : Nat) × List (Raw w))

def packets : Codec Packet :=
  (nat.dep fun k => nat.dep fun d =>
    (((Expr70.label k).pair (Expr70.label d)).lists.pair nat)).pair
    (nat.dep fun w => ((passes w).pair (opt (bit.pair (nat.pair (passes w))))).lists)

def base (p : Packet) : Base := Wire70.base (p.1,⟨p.2.1,[]⟩)
def block (p : Packet) : R.Enum.Block (base p).rows (base p).cols := p.1.2.2.1

def stage {a : Nat} (p : Raw a) : Stage (a+1) :=
  ⟨Wire70.input a p.1,p.1.1.1.2.2,
    p.2.map fun w => ⟨w.1,w.2.1,Wire70.input a w.2.2,w.2.2.1.1.2.2⟩⟩

def inputs (p : Packet) := p.2.2.map stage
theorem full (p : Packet) : ∃ i, packets.atIndex i = p := packets.full p

end EH26.Frame.Wire72
