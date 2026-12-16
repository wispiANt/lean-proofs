module

public import Dow.Basic

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open Finset

namespace Dow

variable {p : ℕ}

def arc (x t : ZMod p) (l : ℕ) : Finset (ZMod p) :=
  (range l).image (fun i : ℕ => x + (i : ZMod p)*t)

theorem mem_arc {x t a : ZMod p} {l : ℕ} :
    a ∈ arc x t l ↔ ∃ i : ℕ, i < l ∧ x + (i : ZMod p)*t = a := by
  simp [arc]

theorem card_arc_le (x t : ZMod p) (l : ℕ) :
    #(arc x t l) ≤ l := card_image_le.trans_eq (card_range _)

variable [Fact p.Prime]

theorem card_arc {x t : ZMod p} {l : ℕ} (ht : t ≠ 0) (hl : l ≤ p) :
    #(arc x t l) = l := by
  unfold arc
  rw [card_image_of_injOn, card_range]
  intro i hi j hj hij
  have he := congrArg ZMod.val (mul_right_cancel₀ ht (add_left_cancel hij))
  rw [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le hl),
      ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hl)] at he
  exact he

theorem mem_arc_iff_val {x t a : ZMod p} {l : ℕ} (ht : t ≠ 0) (hl : l ≤ p) :
    a ∈ arc x t l ↔ ((a-x)/t).val < l := by
  rw [mem_arc]
  constructor
  · rintro ⟨i, hi, rfl⟩
    erw [add_sub_cancel_left, mul_div_cancel_right₀ _ ht, ZMod.val_natCast_of_lt (hi.trans_le hl)]
    exact hi
  · intro h
    refine ⟨_, h, ?_⟩
    erw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ ht, add_sub_cancel]

end Dow
