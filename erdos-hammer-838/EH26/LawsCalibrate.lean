module

public import EH26.LawsModel

@[expose] public section
namespace EH26.Laws.Source
open Erdos838.Extraction Registers
variable {X : Type} {k d : Nat} (s : Source X k d)

def Calibrated (D : Nat → X → Rat) :=
  ∀ i ∈ s.times, ∀ x, Occurs s.L x → ∀ γ, Occurs (s.m x i) γ →
    s.L.mean (fun y => if s.hist i y = s.hist i x ∧ s.cell i y = s.cell i x
      then atom (s.m y i) γ else 0) =
    D i x * s.L.mean (fun y => if s.hist i y = s.hist i x then atom (s.m y i) γ else 0)

end EH26.Laws.Source
