module

public import PaperLib.Computability.Complexity.PolynomialTime.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.Composition

public import PaperLib.Computability.Complexity.PolynomialTime.Combinators

import all PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

@[expose] public section

open Computability
open scoped Classical
namespace ChanPak
noncomputable section
structure Presentation (P : Type) [PartialOrder P] where
  n : ℕ
  label : Fin n ≃ P
variable {P : Type} [PartialOrder P]
def Presentation.rel (p : Presentation P) (i j : ℕ) : Bool :=
  if hi : i < p.n then if hj : j < p.n then decide (p.label ⟨i,hi⟩ ≤ p.label ⟨j,hj⟩)
  else false else false
def Presentation.Sorted (p : Presentation P) : Prop :=
  ∀ i j, p.label i ≤ p.label j → i ≤ j
structure Fast {α Γ : Type} (ea : α → List Γ) {T : α → Type} [∀ x, PartialOrder (T x)]
    (F : ∀ x, Presentation (T x)) : Prop where
  len : ComputableInPolyTime ea unaryUnit (fun x => (F x).n)
  cmp : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
    encodeBool (fun x => (F x.1.1).rel x.1.2 x.2)
end
end ChanPak
