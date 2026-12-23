module

public import SavEight.Defs
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# The definition of `RLTₙ` is the intended one

`carousel δ` is regular, and all its out-sets and in-sets are transitive. By the paper (p. 2)
these properties determine the tournament. This file is not used in the proofs.
-/

namespace SavchenkoEight
open Tournament

theorem carousel_arc {δ : ℕ} (i j : Fin (2 * δ + 1)) : (carousel δ).arc i j ↔
    (i.val < j.val ∧ j.val ≤ i.val + δ) ∨ (j.val < i.val ∧ j.val + δ < i.val) := by
  show (1 ≤ (j - i).val ∧ (j - i).val ≤ δ) ↔ _
  have hi := i.isLt
  have hj := j.isLt
  rw [Fin.sub_def]
  show (1 ≤ (2 * δ + 1 - i.val + j.val) % (2 * δ + 1) ∧ (2 * δ + 1 - i.val + j.val) % (2 * δ + 1) ≤ δ) ↔ _
  rcases Nat.lt_or_ge j.val i.val with h | h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show 2 * δ + 1 - i.val + j.val = (j.val - i.val) + (2 * δ + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]; omega

theorem carousel_regular (δ : ℕ) : (carousel δ).Regular := by
  intro v
  have inj : Function.Injective fun w : Fin (2 * δ + 1) => v + v - w := fun x y h => by
    simpa using h
  rw [← Set.ncard_image_of_injective _ inj]
  congr 1
  ext w
  simp only [Set.mem_image, carousel]
  constructor
  · rintro ⟨u, hu, rfl⟩
    show 1 ≤ (v - (v + v - u)).val ∧ (v - (v + v - u)).val ≤ δ
    rw [show v - (v + v - u) = u - v by abel]; exact hu
  · intro hw
    refine ⟨v + v - w, ?_, by abel⟩
    show 1 ≤ (v + v - w - v).val ∧ (v + v - w - v).val ≤ δ
    rw [show v + v - w - v = v - w by abel]; exact hw

/-- The out-sets are transitive. -/
theorem carousel_out_transitive {δ : ℕ} (v x y z : Fin (2 * δ + 1)) :
    (carousel δ).arc v x → (carousel δ).arc v y → (carousel δ).arc v z →
    (carousel δ).arc x y → (carousel δ).arc y z → (carousel δ).arc x z := by
  simp only [carousel_arc]; omega

/-- The in-sets are transitive. -/
theorem carousel_in_transitive {δ : ℕ} (v x y z : Fin (2 * δ + 1)) :
    (carousel δ).arc x v → (carousel δ).arc y v → (carousel δ).arc z v →
    (carousel δ).arc x y → (carousel δ).arc y z → (carousel δ).arc x z := by
  simp only [carousel_arc]; omega

end SavchenkoEight
