module

public import EH26.CellsMenu

/-! The generated menu covers all tests read on a retained path from
the specified earlier observations, including exterior ones. -/

@[expose] public section
noncomputable section
namespace EH26.Cells
open Geo.Words.Game Geo.Words.Game.Marker EH25.Opt

variable {k G m : Nat} {H : Schedule k} {C : Calendar}

def Menu.predicates (F : Menu C k G m) (T : Tower) (s : Nat) (l : Pool) :=
  F.rules.map fun r => test T s (r l)

/-- All earlier observations of surviving representatives are included
in a common pool. It may also contain unused observations. -/
def Contains (l : Pool) (B : Blocks H) (F : Marker.Cells) (s : Nat) :=
  ∀ j < s, ∀ y ≤ B.last, Marker.lift (F.marker B j y) ∈ l

theorem covered_history {l : Pool} {B : Blocks H} {F : Marker.Cells} {s : Nat}
    (cov : Contains l B F s) (δ : Nat → Nat → Data) (x : Nat) :
    Covered B.copy (((F.draw H).path δ).history H.clock B.copy s x) l := by
  intro t y hy p
  unfold Path.history
  split
  · next h =>
    right
    change Marker.lift ((F.draw H).cell B.copy t y) ∈ l
    rw [F.read (B:=B) p]
    exact cov _ h.1 y hy
  · exact .inl rfl

def priorPool (B : Blocks H) (F : Marker.Cells) (s : Nat) :=
  pairs (fun j y => Marker.lift (F.marker B j y)) (List.range s) (List.range (B.last+1))

end EH26.Cells
