module

public import Mathlib.Tactic

@[expose] public section

open Finset

namespace Window.Pairs
noncomputable section

/-- The row residual in §31.2 is monotone under a right shift. Within a
part this uses the monotone coefficients. Across parts the loss in
score is paid by the unit decrease in inside rank. -/
theorem artificial_residual_right_shift {α : Type*} [DecidableEq α]
    (inside X : Finset α) (c : α → ℝ) (x y : α)
    (hx : x ∈ X) (hy : y ∉ X)
    (hcross : y ∈ inside → x ∈ inside)
    (hwithin : (x ∈ inside ↔ y ∈ inside) → c x ≤ c y)
    (hscore : x ∈ inside → y ∉ inside → c x - c y ≤ 1) :
    (∑ z ∈ X, c z) - (X ∩ inside).card ≤
      (∑ z ∈ insert y (X.erase x), c z) - (insert y (X.erase x) ∩ inside).card := by
  have hy' : y ∉ X.erase x := fun h => hy (mem_of_mem_erase h)
  rw [sum_insert hy', ← sum_erase_add X c hx]
  by_cases hx' : x ∈ inside
  · have hxi := mem_inter.mpr ⟨hx,hx'⟩
    by_cases hyi : y ∈ inside
    · have he : insert y (X.erase x) ∩ inside = insert y ((X ∩ inside).erase x) := by
        ext z
        simp [hyi]
      rw [he, card_insert_of_notMem (fun hh => hy (mem_inter.mp (mem_of_mem_erase hh)).1),
        card_erase_of_mem hxi, Nat.sub_add_cancel (card_pos.mpr ⟨x,hxi⟩)]
      linarith only [hwithin (iff_of_true hx' hyi)]
    · have he : insert y (X.erase x) ∩ inside = (X ∩ inside).erase x := by
        ext z
        simp [hyi]
      rw [he, card_erase_of_mem hxi, Nat.cast_sub (card_pos.mpr ⟨x,hxi⟩), Nat.cast_one]
      linarith only [hscore hx' hyi]
  · have hyi : y ∉ inside := fun h => hx' (hcross h)
    have he : insert y (X.erase x) ∩ inside = X ∩ inside := by
      ext z
      simp [hyi]
      grind
    rw [he]
    linarith only [hwithin (iff_of_false hx' hyi)]

end
end Window.Pairs
