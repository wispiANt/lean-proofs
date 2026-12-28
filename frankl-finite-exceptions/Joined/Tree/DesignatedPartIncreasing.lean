module

public import Joined.Tree.DesignatedTests

@[expose] public section

open Finset Window

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- After conditioning on all prescribed recipients of a group,
the completed repair test with a fixed cap coin is increasing on
each free part. The fixed recipient sets are restored before testing. -/
theorem designated_part_increasing {m N n k l b d upper budget : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (D : Family n) (hD : Shifted D)
    (hd : Disjoint (univ.map σ) (univ.map τ)) (hσ : StrictMono σ) (hτ : StrictMono τ)
    (F : Row n) (hF : Disjoint (univ.map σ ∪ univ.map τ) F) (guard : Prop) [Decidable guard] :
    PartIncreasing k l (fun X => if guard ∧
      upperRankRepair D (univ.map σ) b d upper budget (embedParts σ τ X ∪ F) then (1 : ℝ) else 0) := by
  let P (X : RowPair m N) := upperRankRepair D (univ.map σ) b d upper budget (embedParts σ τ X ∪ F)
  have hI (x : Fin m) : σ x ∈ univ.map σ := mem_map.mpr ⟨x,mem_univ _,rfl⟩
  have hO (x : Fin N) : τ x ∈ univ.map τ := mem_map.mpr ⟨x,mem_univ _,rfl⟩
  have hF₁ (x : Fin m) : σ x ∉ F := fun h => disjoint_left.mp hF (mem_union_left _ (hI x)) h
  have hF₂ (x : Fin N) : τ x ∉ F := fun h => disjoint_left.mp hF (mem_union_right _ (hO x)) h
  have hcross₁ (x : Fin m) (Y : Row N) : σ x ∉ Y.map τ := by
    exact fun h => disjoint_left.mp hd (hI x) (map_subset_map.mpr (subset_univ _) h)
  have hcross₂ (x : Fin N) (X : Row m) : τ x ∉ X.map σ := by
    exact fun h => disjoint_left.mp hd (map_subset_map.mpr (subset_univ _) h) (hO x)
  have hmono (X Y : RowPair m N) (h : P X → P Y) :
      (if guard ∧ P X then (1 : ℝ) else 0) ≤ (if guard ∧ P Y then 1 else 0) := by
    by_cases hx : guard ∧ P X
    · simp only [hx,show guard ∧ P Y from ⟨hx.1,h hx.2⟩,ite_true,le_rfl]
    · rw [if_neg hx]
      split <;> norm_num
  constructor
  · intro X _ x hx y hy hxy
    apply hmono
    intro h
    dsimp only [P] at h ⊢
    have he : embedParts σ τ (rightShift X.1 x y,X.2) = rightShift (embedParts σ τ X) (σ x) (σ y) := by
      simp only [embedParts,rightShift,map_insert,map_erase,erase_union_distrib,
        erase_eq_of_notMem (hcross₁ x X.2),insert_union]
    rw [he]
    exact designated_group_test_shift (K := upper) (L := 0) hD
      (mem_union_left _ (mem_map.mpr ⟨x,hx,rfl⟩)) (by simp [embedParts,hy,hcross₁])
      (hF₁ x) (hF₁ y) (hσ hxy) (fun _ => hI x) (by simpa using h)
  · intro X _ x hx y hy hxy
    apply hmono
    intro h
    dsimp only [P] at h ⊢
    have he : embedParts σ τ (X.1,rightShift X.2 x y) = rightShift (embedParts σ τ X) (τ x) (τ y) := by
      simp only [embedParts,rightShift,map_insert,map_erase,erase_union_distrib,
        erase_eq_of_notMem (hcross₂ x X.1),union_insert]
    rw [he]
    exact designated_group_test_shift (K := upper) (L := 0) hD
      (mem_union_right _ (mem_map.mpr ⟨x,hx,rfl⟩)) (by simp [embedParts,hy,hcross₂])
      (hF₂ x) (hF₂ y) (hτ hxy) (fun h => (hcross₂ y univ h).elim) (by simpa using h)

end WindowTree
