module

public import Joined.LastTools.Esymm

@[expose] public section

open Finset LastTools

namespace WindowTree

variable {α : Type*} [DecidableEq α]

/-- Unnormalized weight of the designs placing exactly `i` marks in
cell `B`, where `A` consists of the remaining labels. This is the
factorization in the likelihood formula of §25.3(b). -/
theorem cellWeight (A B : Finset α) (w : α → ℝ) (j i : ℕ) (hAB : Disjoint A B) :
    (∑ T ∈ ((A ∪ B).powersetCard (j + i)).filter (fun T => (T ∩ B).card = i),
        ∏ x ∈ T, w x) = es A w j * es B w i := by
  let P := (A.powersetCard j) ×ˢ (B.powersetCard i)
  have hB (U V : Finset α) (hu : U ⊆ A) (hv : V ⊆ B) :
      (U ∪ V) ∩ B = V := by
    rw [union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left hu hAB),
      empty_union, inter_eq_left.mpr hv]
  have hA (U V : Finset α) (hu : U ⊆ A) (hv : V ⊆ B) :
      (U ∪ V) \ B = U := by
    rw [union_sdiff_distrib, (disjoint_of_subset_left hu hAB).sdiff_eq_left,
      sdiff_eq_empty_iff_subset.mpr hv, union_empty]
  have hprod :
      (∑ UV ∈ P, (∏ x ∈ UV.1, w x) * (∏ x ∈ UV.2, w x)) = es A w j * es B w i := by
    rw [es, es, sum_mul]
    simp only [P, sum_product, mul_sum]
  rw [← hprod]
  symm
  refine sum_bij (fun UV _ => UV.1 ∪ UV.2) ?_ ?_ ?_ ?_
  · rintro ⟨U, V⟩ hUV
    obtain ⟨⟨hU, hcardU⟩, ⟨hV, hcardV⟩⟩ :=
      (mem_product.mp hUV).imp mem_powersetCard.mp mem_powersetCard.mp
    have hdis := disjoint_of_subset_left hU (disjoint_of_subset_right hV hAB)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨union_subset_union hU hV, by rw [card_union_of_disjoint hdis, hcardU, hcardV]⟩,
      by rw [hB U V hU hV, hcardV]⟩
  · rintro ⟨U, V⟩ hUV ⟨U', V'⟩ hUV' heq
    obtain ⟨hU, hV⟩ := (mem_product.mp hUV).imp
      (fun h => (mem_powersetCard.mp h).1) (fun h => (mem_powersetCard.mp h).1)
    obtain ⟨hU', hV'⟩ := (mem_product.mp hUV').imp
      (fun h => (mem_powersetCard.mp h).1) (fun h => (mem_powersetCard.mp h).1)
    apply Prod.ext
    · simpa only [hA _ _ hU hV, hA _ _ hU' hV'] using congrArg (fun T => T \ B) heq
    · simpa only [hB _ _ hU hV, hB _ _ hU' hV'] using congrArg (fun T => T ∩ B) heq
  · intro T hT
    obtain ⟨⟨hsub, hcard⟩, hi⟩ := (mem_filter.mp hT).imp_left mem_powersetCard.mp
    refine ⟨(T \ B, T ∩ B), mem_product.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩,
      mem_powersetCard.mpr ⟨inter_subset_right, hi⟩⟩, sdiff_union_inter T B⟩
    · intro x hx
      exact (mem_union.mp (hsub (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2
    · change (T \ B).card = j
      have := card_sdiff_add_card_inter T B
      omega
  · rintro ⟨U, V⟩ hUV
    obtain ⟨hU, hV⟩ := (mem_product.mp hUV).imp
      (fun h => (mem_powersetCard.mp h).1) (fun h => (mem_powersetCard.mp h).1)
    exact (prod_union (disjoint_of_subset_left hU (disjoint_of_subset_right hV hAB))).symm

end WindowTree
