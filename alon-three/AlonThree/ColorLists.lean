module

public import AlonThree.DescentSize
public import AlonThree.Setup
public import AlonThree.Spoiled
public import AlonThree.Embed

@[expose] public section

/-! # Splitting balanced exterior lists and assigning block addresses -/

namespace AlonThree.Descent
open Finset Setup MaximumTransversals.Shuffles

variable {X : Type} [Fintype X] {color : X → Fin 3} {b v C : ℕ}

theorem colorList_card (bal : Balanced color) (y : Fin 3) :
    3*(colorList color y).card = Fintype.card X :=
  (balanced_card color bal y).symm

theorem split_colorLists (bal : Balanced color) (wide : 3*W b v ≤ Fintype.card X) :
    ∃ spl : X → I b v, ∀ y i, ((colorList color y).filter fun x => spl x = i).card *
      Fintype.card (I b v) ≤ 2*(colorList color y).card := by
  have width (y : Fin 3) : W b v ≤ (fibre color y).card := by
    change W b v ≤ (colorList color y).card
    have := colorList_card bal y
    omega
  obtain ⟨spl,h⟩ := Slots.cut color (by unfold W; positivity) width
  refine ⟨spl,fun y i => ?_⟩
  simpa only [colorList, fibre, Fintype.card_fin, mem_singleton, card_singleton,
    mul_one, Nat.mul_comm _ 2] using h y {i}

theorem block_address {c : ℝ} {a : Stage c v} (step : Stage.Step b C a) :
    Nonempty (step.next.V ↪ I b v) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin]
  refine step.bound.trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [mul_assoc 10]
  exact Nat.le_mul_of_pos_left _ (by decide)

end AlonThree.Descent
