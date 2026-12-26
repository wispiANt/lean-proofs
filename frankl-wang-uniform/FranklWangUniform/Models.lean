module

public import FranklWangUniform.Statements

@[expose] public section

namespace FranklWangUniform

open Finset

variable {n k : ℕ} {F : Family n} {W : Finset (Fin n)}

@[simp] theorem mem_layer {A : Finset (Fin n)} : A ∈ layer n k ↔ A.card = k := by
  simp [layer, mem_powersetCard]

theorem star_uniform : Uniform k (star k W) := filter_subset _ _

theorem star_threeWise (hW : W.card = 2) : ThreeWise (star k W) := by
  intro A hA B hB C hC
  rw [star, mem_filter] at hA hB hC
  exact hW ▸ card_le_card (subset_inter (subset_inter hA.2 hB.2) hC.2)

theorem star_card (hW : W.card = 2) (hk : 2 ≤ k) : (star k W).card = starSize n k := by
  rw [star, layer, card_filter_powersetCard_subset, hW]
  · simp [starSize]
  · exact subset_univ _
  · simpa [hW] using hk

theorem fourOfFive_uniform : Uniform k (fourOfFive k W) := filter_subset _ _

theorem fourOfFive_threeWise (hW : W.card = 5) : ThreeWise (fourOfFive k W) := by
  intro A hA B hB C hC
  simp only [fourOfFive, mem_filter] at hA hB hC
  have misses (X : Finset (Fin n)) (hX : 4 ≤ (X ∩ W).card) : (W \ X).card ≤ 1 := by
    rw [← card_sdiff_add_card_eq_card (inter_subset_left : W ∩ X ⊆ W),
      sdiff_inter_self_left] at hW
    rw [inter_comm] at hX
    omega
  have hsplit :
      W \ (A ∩ B ∩ C) = (W \ A) ∪ (W \ B) ∪ (W \ C) := by
    ext x
    simp only [mem_sdiff, mem_inter, mem_union]
    tauto
  have hle := card_union_le ((W \ A) ∪ (W \ B)) (W \ C)
  have hle' := card_union_le (W \ A) (W \ B)
  have hpart := card_sdiff_add_card_eq_card
    (inter_subset_left : W ∩ (A ∩ B ∩ C) ⊆ W)
  rw [sdiff_inter_self_left, hsplit] at hpart
  have hsub := card_le_card (inter_subset_right : W ∩ (A ∩ B ∩ C) ⊆ A ∩ B ∩ C)
  have := misses A hA.2
  have := misses B hB.2
  have := misses C hC.2
  omega

/-- Choose an arbitrary outer tail once the trace on `W` has been specified. -/
theorem card_exact_trace (E : Finset (Fin n)) (hE : E ⊆ W) (hk : E.card ≤ k) :
    ((layer n k).filter fun A => A ∩ W = E).card =
      (n - W.card).choose (k - E.card) := by
  have hout : Wᶜ.card = n - W.card := by simp [card_compl]
  rw [← hout, ← card_powersetCard]
  · apply card_bij' (fun A _ => A \ W) (fun T _ => T ∪ E)
    · intro A hA
      simp only [mem_filter, mem_layer] at hA
      refine mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        simp only [mem_sdiff] at hx
        simpa using hx.2
      · have h := card_sdiff_add_card_eq_card (inter_subset_left : A ∩ W ⊆ A)
        rw [sdiff_inter_self_left, hA.1, hA.2] at h
        omega
    · intro T hT
      obtain ⟨hT, hTc⟩ := mem_powersetCard.mp hT
      have hdis : Disjoint T E := by
        rw [disjoint_left]
        intro x hx hx'
        have := hT hx
        simp only [mem_compl] at this
        exact this (hE hx')
      simp only [mem_filter, mem_layer]
      refine ⟨?_, ?_⟩
      · rw [card_union_of_disjoint hdis, hTc]
        omega
      · ext x
        have ha : x ∈ T → x ∉ W := fun hx => by simpa using hT hx
        have hb : x ∈ E → x ∈ W := fun hx => hE hx
        simp only [mem_inter, mem_union]
        tauto
    · intro A hA
      have h := (mem_filter.mp hA).2
      rw [← h]
      ext x
      simp only [mem_union, mem_sdiff, mem_inter]
      tauto
    · intro T hT
      have hT := (mem_powersetCard.mp hT).1
      ext x
      have ha : x ∈ T → x ∉ W := fun hx => by simpa using hT hx
      have hb : x ∈ E → x ∈ W := fun hx => hE hx
      simp only [mem_sdiff, mem_union]
      tauto

theorem fourOfFive_card (hW : W.card = 5) (hk : 4 ≤ k) :
    (fourOfFive k W).card = fourOfFiveSize n k := by
  let trace (E : Finset (Fin n)) := (layer n k).filter fun A => A ∩ W = E
  have hdecomp : fourOfFive k W = (W.powersetCard 4).biUnion trace ∪ trace W := by
    ext A
    simp only [fourOfFive, mem_filter, mem_union, mem_biUnion, mem_powersetCard, trace]
    have hsub : A ∩ W ⊆ W := inter_subset_right
    have hle := card_le_card hsub
    constructor
    · rintro ⟨hA, hrank⟩
      by_cases h4 : (A ∩ W).card = 4
      · exact Or.inl ⟨A ∩ W, ⟨hsub, h4⟩, hA, rfl⟩
      · exact Or.inr ⟨hA, eq_of_subset_of_card_le hsub (by omega)⟩
    · rintro (⟨E, ⟨_, hE⟩, hA, he⟩ | ⟨hA, he⟩)
      · exact ⟨hA, by rw [he, hE]⟩
      · exact ⟨hA, by rw [he, hW]; decide⟩
  have hd : Disjoint ((W.powersetCard 4).biUnion trace) (trace W) := by
    rw [disjoint_left]
    intro A hA hAW
    obtain ⟨E, hE, he⟩ := mem_biUnion.mp hA
    have h4 := (mem_powersetCard.mp hE).2
    have hn := (mem_filter.mp he).2.symm.trans (mem_filter.mp hAW).2
    rw [hn] at h4
    omega
  have hp : (↑(W.powersetCard 4) : Set (Finset (Fin n))).PairwiseDisjoint trace := by
    intro E _ G _ hne
    rw [Function.onFun, disjoint_left]
    intro A he hg
    exact hne ((mem_filter.mp he).2.symm.trans (mem_filter.mp hg).2)
  have hsum : ((W.powersetCard 4).biUnion trace).card = 5 * (n - 5).choose (k - 4) := by
    rw [card_biUnion hp]
    have hj (E) (he : E ∈ W.powersetCard 4) :
        (trace E).card = (n - 5).choose (k - 4) := by
      obtain ⟨hsub, he⟩ := mem_powersetCard.mp he
      simpa [trace, hW, he] using card_exact_trace E hsub (he.symm ▸ hk)
    rw [sum_congr rfl hj, sum_const, smul_eq_mul, card_powersetCard, hW]
    rfl
  rw [hdecomp, card_union_of_disjoint hd, hsum, fourOfFiveSize]
  congr 1
  split_ifs with h
  · simpa [trace, hW] using card_exact_trace W (Subset.rfl) (hW.symm ▸ h)
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro A ha
    have ha' := (mem_filter.mp ha).2
    have hcard := mem_layer.mp (mem_filter.mp ha).1
    have hle := card_le_card (inter_subset_left : A ∩ W ⊆ A)
    rw [ha'] at hle
    omega

theorem models_attain (hrange : InRange n k) (hm : IsExtremalModel k F) :
    Uniform k F ∧ ThreeWise F ∧ F.card = starSize n k := by
  rcases hm with ⟨W, hW, rfl⟩ | ⟨hk, htie, W, hW, rfl⟩
  · exact ⟨star_uniform, star_threeWise hW, star_card hW hrange.1⟩
  · exact ⟨fourOfFive_uniform, fourOfFive_threeWise hW, (fourOfFive_card hW hk).trans htie⟩

end FranklWangUniform
