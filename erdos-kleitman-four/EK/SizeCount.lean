module

public import EK.Basic

@[expose] public section


open Finset
namespace EK
variable {k : ℕ} {F : Family k}

/-- Keep the first two missing layers and all lower layers in the count. -/
theorem size_count (hk : 3 ≤ k) (big : target k ≤ F.card) :
    ((4*k+1).choose k - (4*k+1-2).choose k) + (4*k+1-2).choose (k-3) +
      ((univ \ F).filter (fun A => A.card = k+1)).card +
      ((univ \ F).filter (fun A => A.card = k+2)).card ≤
      ∑ j ∈ range (k+1), (F.filter (fun A => A.card = j)).card := by
  let L := (range (k+1)).biUnion fun j => F.filter (fun A => A.card = j)
  let H : Family k := (Icc (k+1) (4*k+1)).biUnion fun j => powersetCard j univ
  let B := (univ \ F).filter (fun A => A.card = k+1)
  let D := (univ \ F).filter (fun A => A.card = k+2)
  have ch : H.card = ∑ j ∈ Icc (k+1) (4*k+1), (4*k+1).choose j := by
    unfold H
    rw [card_biUnion]
    · simp [card_powersetCard, Point]
    · intro i _ j _ hij
      exact disjoint_left.mpr fun _ hi hj =>
        hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)
  have memH {A : Finset (Point k)} (ha : k+1 ≤ A.card) : A ∈ H := by
    have ht : A.card ≤ 4*k+1 := by simpa [Point] using card_le_card (subset_univ A)
    exact mem_biUnion.mpr ⟨_,mem_Icc.mpr ⟨ha,ht⟩,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  have sub : F ∪ B ∪ D ⊆ L ∪ H := by
    intro A ha
    rcases mem_union.mp ha with h|h
    · rcases mem_union.mp h with f|b
      · by_cases h : k+1 ≤ A.card
        · exact mem_union_right _ (memH h)
        · exact mem_union_left _ (mem_biUnion.mpr
            ⟨A.card,mem_range.mpr (by omega),mem_filter.mpr ⟨f,rfl⟩⟩)
      · exact mem_union_right _ (memH (mem_filter.mp b).2.ge)
    · exact mem_union_right _ (memH (by have := (mem_filter.mp h).2; omega))
  have fb : Disjoint F B := disjoint_left.mpr fun _ h b =>
    (mem_sdiff.mp (mem_filter.mp b).1).2 h
  have fd : Disjoint (F ∪ B) D := by
    rw [disjoint_union_left]
    exact ⟨disjoint_left.mpr fun _ h d => (mem_sdiff.mp (mem_filter.mp d).1).2 h,
      disjoint_left.mpr fun _ b d => by
        have := (mem_filter.mp b).2
        have := (mem_filter.mp d).2
        omega⟩
  have h := (card_le_card sub).trans ((card_union_le L H).trans
    (Nat.add_le_add (show L.card ≤ ∑ j ∈ range (k+1), (F.filter (fun A => A.card = j)).card
      from card_biUnion_le) ch.le))
  rw [card_union_of_disjoint fd, card_union_of_disjoint fb] at h
  unfold B D at h
  rw [target, ite_eq_left hk] at big
  omega

end EK
