module

public import Mathlib.Data.Fintype.BigOperators
public import Joined.Recover.SectionData

@[expose] public section

open Finset

namespace Window.Recover

/-- Choosing prescribed numbers from disjoint parts is a product of choices. -/
theorem partition_count {α ι : Type*} [DecidableEq α] [Fintype α] [Fintype ι]
    (A : ι → Finset α) (z : ι → ℕ)
    (hDisj : (Set.univ : Set ι).PairwiseDisjoint A) :
    ((univ.powerset).filter fun X =>
      X ⊆ (univ : Finset ι).biUnion A ∧ ∀ c, (X ∩ A c).card = z c).card =
      ∏ c, (A c).card.choose (z c) := by
  classical
  let S : Finset (Finset α) := (univ.powerset).filter fun X =>
    X ⊆ (univ : Finset ι).biUnion A ∧ ∀ c, (X ∩ A c).card = z c
  have hInter (Y : ∀ c, (A c).powersetCard (z c)) (c : ι) :
      ((univ : Finset ι).biUnion (fun j => (Y j).val)) ∩ A c = (Y c).val := by
    ext x
    simp only [mem_inter,mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨⟨j,hx⟩,hc⟩
      have hj : x ∈ A j := (mem_powersetCard.mp (Y j).property).1 hx
      by_cases h : j = c
      · subst j
        exact hx
      · exact (disjoint_left.mp (hDisj (Set.mem_univ j) (Set.mem_univ c) h) hj hc).elim
    · intro hx
      exact ⟨⟨c,hx⟩,(mem_powersetCard.mp (Y c).property).1 hx⟩
  let e : S ≃ (∀ c, (A c).powersetCard (z c)) :=
    { toFun := fun X c => ⟨X.val ∩ A c,mem_powersetCard.mpr
        ⟨inter_subset_right,(mem_filter.mp X.property).2.2 c⟩⟩
      invFun := fun Y => ⟨univ.biUnion (fun c => (Y c).val),mem_filter.mpr
        ⟨mem_powerset.mpr (subset_univ _),by
          constructor
          · intro x hx
            obtain ⟨c,hc,hx⟩ := mem_biUnion.mp hx
            exact mem_biUnion.mpr ⟨c,hc,(mem_powersetCard.mp (Y c).property).1 hx⟩
          · intro c
            exact (congrArg Finset.card (hInter Y c)).trans (mem_powersetCard.mp (Y c).property).2⟩⟩
      left_inv := by
        intro X
        apply Subtype.ext
        ext x
        simp only [mem_biUnion,mem_univ,true_and,mem_inter]
        constructor
        · rintro ⟨c,hx,_⟩
          exact hx
        · intro hx
          obtain ⟨c,_,hc⟩ := mem_biUnion.mp ((mem_filter.mp X.property).2.1 hx)
          exact ⟨c,hx,hc⟩
      right_inv := by
        intro Y
        funext c
        apply Subtype.ext
        exact hInter Y c }
  change S.card = _
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_pi]
  simp only [Fintype.card_coe, card_powersetCard]

theorem card_eq_sum_partition {α ι : Type*} [DecidableEq α] [Fintype ι]
    (X : Finset α) (A : ι → Finset α) (hDisj : (Set.univ : Set ι).PairwiseDisjoint A)
    (hCover : X ⊆ (univ : Finset ι).biUnion A) :
    X.card = ∑ c, (X ∩ A c).card := by
  classical
  have hX : X = (univ : Finset ι).biUnion (fun c => X ∩ A c) := by
    ext x
    simp only [mem_biUnion,mem_univ,true_and,mem_inter]
    constructor
    · intro hx
      obtain ⟨c,_,hc⟩ := mem_biUnion.mp (hCover hx)
      exact ⟨c,hx,hc⟩
    · rintro ⟨c,hx,_⟩
      exact hx
  conv_lhs => rw [hX]
  apply card_biUnion
  intro j _ k _ hjk
  exact (hDisj (Set.mem_univ j) (Set.mem_univ k) hjk).mono inter_subset_right inter_subset_right

end Window.Recover
