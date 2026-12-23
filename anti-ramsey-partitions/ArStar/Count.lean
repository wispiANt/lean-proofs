module

public import ArStar.Exchange

@[expose] public section

/-! Counting supersets, and the LYM inequality inside a set. -/

namespace ArStar

open Finset

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- At least `C(|W|-|R|, m-|R|)` sets of size `m` contain `R`. -/
lemma card_supersets_ge (R : Finset W) {m : ℕ} (hR : R.card ≤ m) :
    (Fintype.card W - R.card).choose (m - R.card) ≤
      ((powersetCard m univ).filter fun M : Finset W => R ⊆ M).card := by
  rw [← card_compl, ← card_powersetCard]
  refine card_le_card_of_injOn (fun C => R ∪ C) ?_ ?_
  · intro C hC
    simp only [mem_coe, mem_powersetCard] at hC
    have hd : Disjoint R C := (disjoint_compl_right (a := R)).mono_right hC.1
    simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and]
    exact ⟨by rw [card_union_of_disjoint hd, hC.2]; omega, subset_union_left⟩
  · intro C hC C' hC' h
    simp only [mem_coe, mem_powersetCard] at hC hC'
    have hd : Disjoint R C := (disjoint_compl_right (a := R)).mono_right hC.1
    have hd' : Disjoint R C' := (disjoint_compl_right (a := R)).mono_right hC'.1
    have h' : R ∪ C = R ∪ C' := h
    rw [← union_sdiff_cancel_left hd, h', union_sdiff_cancel_left hd']

omit [Fintype W] in
/-- LYM for an indexed antichain of subsets of `M`. -/
lemma lym_in {ι : Type*} [DecidableEq ι] (I : Finset ι) (R : ι → Finset W) (M : Finset W)
    (hM : ∀ i ∈ I, R i ⊆ M) (ha : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ R i ⊆ R j) :
    ∑ i ∈ I, ((M.card.choose (R i).card : ℚ))⁻¹ ≤ 1 := by
  classical
  let S : ι → Finset M := fun i => (R i).subtype (· ∈ M)
  have hmap : ∀ i ∈ I, (S i).map (Function.Embedding.subtype _) = R i := by
    intro i hi
    exact subtype_map_of_mem fun x hx => hM i hi hx
  have hcard : ∀ i ∈ I, (S i).card = (R i).card := by
    intro i hi; rw [← hmap i hi, card_map]
  have hsub : ∀ i ∈ I, ∀ j ∈ I, S i ⊆ S j → R i ⊆ R j := by
    intro i hi j hj h
    rw [← hmap i hi, ← hmap j hj]; exact map_subset_map.2 h
  have hinj : Set.InjOn S I := by
    intro i hi j hj h
    by_contra hne
    exact ha i hi j hj hne (hsub i hi j hj (by rw [h]))
  have hanti : IsAntichain (· ⊆ ·) ((I.image S : Finset (Finset M)) : Set (Finset M)) := by
    intro A hA B hB hne hAB
    simp only [coe_image, Set.mem_image, mem_coe] at hA hB
    obtain ⟨i, hi, rfl⟩ := hA
    obtain ⟨j, hj, rfl⟩ := hB
    exact ha i hi j hj (fun e => hne (by rw [e])) (hsub i hi j hj hAB)
  have := lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℚ) hanti
  rw [sum_image hinj, Fintype.card_coe] at this
  refine le_trans (le_of_eq ?_) this
  exact sum_congr rfl fun i hi => by rw [hcard i hi]

end ArStar
