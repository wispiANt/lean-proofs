module

public import ChanPak.ComparatorBasic
public import ChanPak.Logic

@[expose] public section

open Computability
namespace ChanPak
def EasyRatio := ∀ {α Γ : Type} [Finite Γ] {ea : α → List Γ} {P : α → Marked},
  FastMarked ea P → ∀ {A B : α → ℕ}, ComputableInPolyTime ea encodeBinaryNat A →
    ComputableInPolyTime ea encodeBinaryNat B →
    PH ea (fun x => ratio (P x) = (A x : ℚ) / (B x : ℚ))
end ChanPak
