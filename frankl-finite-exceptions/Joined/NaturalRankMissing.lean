module

public import Joined.BoundaryTestDeviation
public import Joined.NaturalRankTests

@[expose] public section

open Finset Window WindowCompare LastStretch

namespace WindowRanks

open Classical in
theorem natural_rank_missing_mean (a : Parameters) (V U : Finset ℕ) (D : Family a.n) (k l : ℕ) :
    let E := naturalRankFamily a V U D k l
    density (V.powersetCard k ×ˢ U.powersetCard l) (· ∉ E) =
      partitionMean V U k l (fun X Y => if positionRow a.n (X ∪ Y) ∉ D then 1 else 0) := by
  classical
  intro E
  rw [product_deletion_event_density]
  apply avg_congr
  intro X hX hXc
  apply avg_congr
  intro Y hY hYc
  have H : (X,Y) ∈ V.powersetCard k ×ˢ U.powersetCard l :=
    mem_product.mpr ⟨mem_powersetCard.mpr ⟨hX,hXc⟩,mem_powersetCard.mpr ⟨hY,hYc⟩⟩
  simp [E,naturalRankFamily,H]

open Classical in
theorem natural_rank_missing_right_mean (a : Parameters) (V U : Finset ℕ) (D : Family a.n)
    (k l y : ℕ) (hl : 0 < l) (hy : y ∈ U) :
    let S := V.powersetCard k ×ˢ U.powersetCard l
    let E := naturalRankFamily a V U D k l
    density (S.filter (fun X => y ∈ X.2)) (· ∉ E) =
      boundaryTestMean V U k l (fun X Y => if positionRow a.n (X ∪ Y) ∉ D then 1 else 0) (.right y) := by
  classical
  intro S E
  let F := S.filter (· ∉ E)
  let Q := S.filter (fun X => y ∈ X.2)
  have he : Q.filter (· ∉ E) = Q.filter (· ∈ F) := by
    apply filter_congr
    intro X hX
    simp [F,(mem_filter.mp hX).1]
  have hEq : density Q (· ∉ E) = density Q (· ∈ F) := by unfold density; rw [he]
  have hL : l-1+1=l := by omega
  have H := product_slice_right_link V U k (l-1) F y hy
  rw [hL] at H
  rw [hEq,H]
  change partitionMean V (U.erase y) k (l-1) (fun X Y => if (X,insert y Y) ∈ F then 1 else 0) = _
  apply avg_congr
  intro X hX hXc
  apply avg_congr
  intro Y hY hYc
  have hn : y ∉ Y := fun h => (notMem_erase _ _) (hY h)
  have hXY : (X,insert y Y) ∈ S :=
    mem_product.mpr ⟨mem_powersetCard.mpr ⟨hX,hXc⟩,
      mem_powersetCard.mpr ⟨insert_subset hy (hY.trans (erase_subset _ _)),by
        rw [card_insert_of_notMem hn,hYc,hL]⟩⟩
  simp only [S] at hXY
  simp only [F,E,S,naturalRankFamily,mem_filter,hXY,true_and]

end WindowRanks
