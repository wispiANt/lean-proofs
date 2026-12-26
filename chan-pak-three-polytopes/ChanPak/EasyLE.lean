module

public import ChanPak.Logic
public import ChanPak.Presentation
public import PaperLib.Order.Extension.LinearExtension

@[expose] public section

open Computability
namespace ChanPak
def EasyLE := ∀ {α Γ : Type} [Finite Γ] {ea : α → List Γ} {T : α → Type}
    [∀ x, PartialOrder (T x)] [∀ x, Fintype (T x)] {F : ∀ x, Presentation (T x)},
    Fast ea F → (∀ x, (F x).Sorted) → ∀ {v : α → ℕ},
    ComputableInPolyTime ea encodeBinaryNat v →
    PH ea (fun x => v x = Order.linearExtensionCount (T x))
end ChanPak
