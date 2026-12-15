module

public import Fusible

public section

/-!
# Proved solution

Comparator checks that the declaration below has exactly the statement of its counterpart in
`Challenge.lean` and uses only the permitted axioms. The proof is in `Fusible.Main`.
-/

namespace FusibleNumber

theorem conj_7_1 (x y q : ℚ) (n : ℕ) (fus_x : IsFusible x) (fus_y : IsFusible y) (lt : x < y)
    (nmem_Ioo : ∀ z, IsFusible z → z ∉ Set.Ioo x y) :
    let m := y - x
    let ℓ (n : ℕ) := y + 1 - m / 2 ^ n
    IsFusible q → q ∈ Set.Ico (ℓ n) (ℓ (n + 1)) → IsFusible (2 * q - 1 - x - (2 - 1 / 2 ^ n) * m) :=
  Main.conj_7_1 x y q n fus_x fus_y lt nmem_Ioo

end FusibleNumber
