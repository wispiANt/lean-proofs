module

public import Fusible.IntegrationFinal

@[expose] public section

/-!
# Conjecture 7.1 of Erickson, Nivasch and Xu

`FusibleNumber.Main.conj_7_1` has the type stated in `Challenge.lean`. It applies
`Integration.partner_final`: `InIv x y q n` bundles the base, successor and window hypotheses;
`IsFusible q` is passed separately. `partner x y q n` is the other operand in the fusion yielding `q`.
-/

namespace FusibleNumber.Main

open FusibleNumber.TheoremC.HeightBridge.EB

theorem conj_7_1 (x y q : ℚ) (n : ℕ) (fus_x : IsFusible x) (fus_y : IsFusible y) (lt : x < y)
    (nmem_Ioo : ∀ z, IsFusible z → z ∉ Set.Ioo x y) :
    let m := y - x
    let ℓ (n : ℕ) := y + 1 - m / 2 ^ n
    IsFusible q → q ∈ Set.Ico (ℓ n) (ℓ (n + 1)) → IsFusible (2 * q - 1 - x - (2 - 1 / 2 ^ n) * m) := by
  intro m ℓ fq iv
  exact Integration.partner_final x y q n ⟨fus_x, fus_y, lt, nmem_Ioo, iv⟩ fq

end FusibleNumber.Main
