module

public import TokThreshold.Definitions

@[expose] public section

/-! Consequences of testing against repeated members, before any compression. -/
open Finset EF
namespace TokThreshold
variable {n t : ℕ} {A : Family n} {X Y Z : PointSet n}

theorem triple_iff : Triple t A ↔
    ∀ X ∈ A, ∀ Y ∈ A, ∀ Z ∈ A, t ≤ (X ∩ Y ∩ Z).card := by
  constructor
  · intro h X hx Y hy Z hz
    let V : Fin 3 → PointSet n := fun i => if i = 0 then X else if i = 1 then Y else Z
    have hv : ∀ i, V i ∈ A := by
      intro i
      unfold V
      split
      · exact hx
      split <;> assumption
    refine (h V hv).trans (card_le_card ?_)
    intro x hx'
    have hm := (mem_filter.mp hx').2
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨hm 0, hm 1⟩, hm 2⟩
  · intro h V hv
    refine (h _ (hv 0) _ (hv 1) _ (hv 2)).trans (card_le_card ?_)
    intro x hx
    rw [mem_inter, mem_inter] at hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · exact hx.1.1
    · exact hx.1.2
    · exact hx.2

theorem Eligible.pair (h : Eligible t A) : Pair (t+1) A := by
  intro X hx Y hy
  have inter := (triple_iff.mp h.1) X hx Y hy
  by_contra hn
  have eq (Z : PointSet n) (hz : Z ∈ A) : X ∩ Y ∩ Z = X ∩ Y :=
    eq_of_subset_of_card_le inter_subset_left ((show (X ∩ Y).card ≤ t by omega).trans (inter Z hz))
  have hc := inter X hx
  rw [eq X hx] at hc
  apply h.2
  refine ⟨X ∩ Y, by omega, fun Z hz => ?_⟩
  exact (eq Z hz) ▸ (show X ∩ Y ∩ Z ⊆ Z from inter_subset_right)

theorem Eligible.size (h : Eligible t A) (hx : X ∈ A) : t+2 ≤ X.card := by
  have hs := h.pair X hx X hx
  rw [inter_self] at hs
  by_contra hn
  obtain ⟨C,hC,hc⟩ := exists_subset_card_eq (show t ≤ X.card by omega)
  apply h.2
  refine ⟨C,hc,fun Y hy => hC.trans ?_⟩
  have he : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left
    ((show X.card ≤ t+1 by omega).trans (h.pair X hx Y hy))
  exact he ▸ (show X ∩ Y ⊆ Y from inter_subset_right)

theorem small : Small := by
  intro n t ht hn A h
  obtain ⟨C,_,hc⟩ := exists_subset_card_eq
    (show t ≤ (univ : PointSet n).card by simpa using ht)
  refine h.2 ⟨C,hc,fun X hx => ?_⟩
  have hs := h.size hx
  have he : X = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_univ,Fintype.card_fin]; omega)
  rw [he]
  exact subset_univ _
end TokThreshold
