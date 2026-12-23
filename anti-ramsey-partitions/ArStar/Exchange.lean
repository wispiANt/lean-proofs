module

public import ArStar.Basic

@[expose] public section

/-! Small general tools. -/

namespace ArStar

open Finset

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- A function on sets which does not change under exchanging one element is constant on the
`s`-subsets of `X`. -/
lemma exchange_const {β : Type*} (g : Finset W → β) (X : Finset W) (s : ℕ)
    (h : ∀ (U : Finset W) (a a' : W), U.card + 1 = s → a ∉ U → a' ∉ U → a ≠ a' →
      insert a U ⊆ X → insert a' U ⊆ X → g (insert a U) = g (insert a' U)) :
    ∀ A A' : Finset W, A ⊆ X → A' ⊆ X → A.card = s → A'.card = s → g A = g A' := by
  have key : ∀ (n : ℕ) (A A' : Finset W), (A \ A').card = n → A ⊆ X → A' ⊆ X → A.card = s →
      A'.card = s → g A = g A' := by
    intro n
    induction n with
    | zero =>
      intro A A' h0 _ _ hA hA'
      have : A ⊆ A' := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h0)
      rw [eq_of_subset_of_card_le this (by omega)]
    | succ n ih =>
      intro A A' hn hAX hA'X hA hA'
      obtain ⟨a, ha⟩ : (A \ A').Nonempty := card_pos.1 (by omega)
      have hc : (A' \ A).card = (A \ A').card := card_sdiff_comm (by omega)
      obtain ⟨b, hb⟩ : (A' \ A).Nonempty := card_pos.1 (by omega)
      rw [mem_sdiff] at ha hb
      have hab : a ≠ b := fun e => hb.2 (e ▸ ha.1)
      have hbU : b ∉ A.erase a := fun h => hb.2 (mem_of_mem_erase h)
      have hsub : insert b (A.erase a) ⊆ X :=
        insert_subset (hA'X hb.1) ((erase_subset _ _).trans hAX)
      have e1 : g A = g (insert b (A.erase a)) := by
        have := h (A.erase a) a b (by rw [card_erase_of_mem ha.1]; have := card_pos.2 ⟨a, ha.1⟩; omega)
          (notMem_erase _ _) hbU hab (by rw [insert_erase ha.1]; exact hAX) hsub
        rwa [insert_erase ha.1] at this
      rw [e1]
      refine ih _ _ ?_ hsub hA'X ?_ hA'
      · have : insert b (A.erase a) \ A' = (A \ A').erase a := by
          ext z
          simp only [mem_sdiff, mem_insert, mem_erase]
          constructor
          · rintro ⟨rfl | ⟨h1, h2⟩, h3⟩
            · exact absurd hb.1 h3
            · exact ⟨h1, h2, h3⟩
          · rintro ⟨h1, h2, h3⟩; exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
        rw [this, card_erase_of_mem (by simp [ha.1, ha.2]), hn]; rfl
      · rw [card_insert_of_notMem hbU, card_erase_of_mem ha.1]
        have := card_pos.2 ⟨a, ha.1⟩; omega
  intro A A' hAX hA'X hA hA'
  exact key _ A A' rfl hAX hA'X hA hA'

/-- Splits of a set whose colour is not used on the two parts. -/
lemma Good.split {f : Finset W → ℕ} (hf : Good f) {A D : Finset W} (hA : A ≠ ∅) (hD : D ≠ ∅)
    (hd : Disjoint A D) (hu : A ∪ D ≠ univ) (h1 : f (A ∪ D) ≠ f A) (h2 : f (A ∪ D) ≠ f D) :
    f A = f D := by
  by_contra h
  rcases hf.tri A D hA hD hd hu h with h | h
  · exact h1 h
  · exact h2 h

/-- If a family of sets is closed under complement and `P` never holds for a set and its complement,
at most half of the family satisfies `P`. -/
lemma half_card (𝒰 : Finset (Finset W)) (hc : ∀ S ∈ 𝒰, Sᶜ ∈ 𝒰) (P : Finset W → Prop)
    [DecidablePred P] (hP : ∀ S ∈ 𝒰, P S → ¬ P Sᶜ) : 2 * (𝒰.filter P).card ≤ 𝒰.card := by
  have hd : Disjoint (𝒰.filter P) ((𝒰.filter P).image compl) := by
    rw [Finset.disjoint_left]
    intro S hS hS'
    simp only [mem_image, mem_filter] at hS hS'
    obtain ⟨T, ⟨hT, hPT⟩, rfl⟩ := hS'
    exact hP T hT hPT hS.2
  have hi : ((𝒰.filter P).image compl).card = (𝒰.filter P).card :=
    card_image_of_injective _ compl_injective
  have : 𝒰.filter P ∪ (𝒰.filter P).image compl ⊆ 𝒰 := by
    intro S hS
    simp only [mem_union, mem_image, mem_filter] at hS
    rcases hS with h | ⟨T, ⟨hT, -⟩, rfl⟩
    · exact h.1
    · exact hc T hT
  have := card_le_card this
  rw [card_union_of_disjoint hd, hi] at this
  omega

end ArStar
