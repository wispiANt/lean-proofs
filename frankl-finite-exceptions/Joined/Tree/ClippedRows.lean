module

public import Mathlib.Tactic
public import Joined.Window.Defs

@[expose] public section

open Finset Window

namespace WindowTree

/-- A single leaf passes at the artificial bottom. Above it, passing
requires membership in the original shifted family. -/
def clippedRowPass {n : ℕ} (D : Family n) (inside : Row n) (d low high : ℕ)
    (X : Row n) : Prop :=
  X.card = d ∧ low ≤ (X ∩ inside).card ∧ (X ∩ inside).card ≤ high ∧
    ((X ∩ inside).card = low ∨ X ∈ D)

private theorem shift_card {n : ℕ} {X : Row n} {x y : Fin n}
    (hx : x ∈ X) (hy : y ∉ X) : (rightShift X x y).card = X.card := by
  rw [rightShift, card_insert_of_notMem (fun h => hy (mem_of_mem_erase h)), card_erase_of_mem hx,
    Nat.sub_add_cancel (card_pos.mpr ⟨x, hx⟩)]

private theorem shift_rank_same {n : ℕ} {X inside : Row n} {x y : Fin n}
    (hx : x ∈ X) (hy : y ∉ X) (hI : x ∈ inside ↔ y ∈ inside) :
    (rightShift X x y ∩ inside).card = (X ∩ inside).card := by
  by_cases h : x ∈ inside
  · have he : rightShift X x y ∩ inside = rightShift (X ∩ inside) x y := by
      ext z
      have h' := hI.mp h
      grind [rightShift]
    rw [he, shift_card (mem_inter.mpr ⟨hx, h⟩) (fun h' => hy (mem_inter.mp h').1)]
  · have he : rightShift X x y ∩ inside = X ∩ inside := by
      ext z
      have h' : y ∉ inside := fun hy' => h (hI.mpr hy')
      grind [rightShift]
    rw [he]

private theorem shift_rank_down {n : ℕ} {X inside : Row n} {x y : Fin n}
    (hx : x ∈ inside) (hy : y ∉ inside) :
    (rightShift X x y ∩ inside).card =
      (X ∩ inside).card - if x ∈ X then 1 else 0 := by
  have he : rightShift X x y ∩ inside = (X ∩ inside).erase x := by
    ext z
    grind [rightShift]
  rw [he, card_erase_eq_ite]
  by_cases h : x ∈ X <;> simp [h, hx, mem_inter]

/-- A right shift preserves the clipped row test when it preserves the
rank or decreases a rank strictly above the artificial bottom. -/
theorem clippedRowPass_shift {n d low high : ℕ} {D : Family n} {X inside : Row n} {x y : Fin n}
    (hD : Shifted D) (hpass : clippedRowPass D inside d low high X)
    (hx : x ∈ X) (hy : y ∉ X) (hxy : x < y)
    (hinside : y ∈ inside → x ∈ inside)
    (hroom : x ∈ inside → y ∉ inside → low < (X ∩ inside).card) :
    clippedRowPass D inside d low high (rightShift X x y) := by
  obtain ⟨hcard, hlo, hhi, haccept⟩ := hpass
  refine ⟨(shift_card hx hy).trans hcard, ?_⟩
  by_cases hxi : x ∈ inside
  · by_cases hyi : y ∈ inside
    · rw [shift_rank_same hx hy (iff_of_true hxi hyi)]
      exact ⟨hlo, hhi, haccept.imp id (fun h => hD X x y h hx hy hxy)⟩
    · have hgt := hroom hxi hyi
      rw [shift_rank_down hxi hyi, ite_eq_left hx]
      refine ⟨by omega, by omega, ?_⟩
      exact Or.inr (hD X x y (haccept.resolve_left (ne_of_gt hgt)) hx hy hxy)
  · have hyi : y ∉ inside := fun h => hxi (hinside h)
    rw [shift_rank_same hx hy (iff_of_false hxi hyi)]
    exact ⟨hlo, hhi, haccept.imp id (fun h => hD X x y h hx hy hxy)⟩

/-- If the inside label to be removed occurs in a bottom row, transfer
an inside label from a row above the bottom into that row. The second
row receives the new outside label. -/
theorem clippedRowPass_relay {n d low high : ℕ} {D : Family n} {X Y inside : Row n}
    {x y z : Fin n} (hD : Shifted D) (hdis : Disjoint X Y)
    (hX : clippedRowPass D inside d low high X) (hY : clippedRowPass D inside d low high Y)
    (hbottom : (X ∩ inside).card = low) (habove : low < (Y ∩ inside).card)
    (hx : x ∈ X) (hz : z ∈ Y) (hy : y ∉ X ∪ Y)
    (hxi : x ∈ inside) (hzi : z ∈ inside) (hyi : y ∉ inside) (hzy : z < y) :
    clippedRowPass D inside d low high (rightShift X x z) ∧
      clippedRowPass D inside d low high (rightShift Y z y) ∧
      Disjoint (rightShift X x z) (rightShift Y z y) ∧
      rightShift X x z ∪ rightShift Y z y = rightShift (X ∪ Y) x y := by
  have hzX : z ∉ X := fun h => disjoint_left.mp hdis h hz
  have hxY : x ∉ Y := fun h => disjoint_left.mp hdis hx h
  have hxy : x ≠ y := fun e => hy (mem_union_left _ (e ▸ hx))
  have hzy' : z ≠ y := ne_of_lt hzy
  have hzx : z ≠ x := fun e => hzX (e ▸ hx)
  have hyX : y ∉ X := fun h => hy (mem_union_left _ h)
  have hyY : y ∉ Y := fun h => hy (mem_union_right _ h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [clippedRowPass, shift_card hx hzX, shift_rank_same hx hzX (iff_of_true hxi hzi)]
    exact ⟨hX.1, hX.2.1, hX.2.2.1, Or.inl hbottom⟩
  · exact clippedRowPass_shift hD hY hz hyY hzy (fun h => (hyi h).elim) (fun _ _ => habove)
  · rw [Finset.disjoint_left] at *
    grind [rightShift]
  · ext a
    grind [rightShift]

end WindowTree
