module

public import Joined.Tree.DeletedScoreRegression
public import Joined.Tree.UniformIncidence

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowTree

private theorem supersets_in_slice_card {α : Type*} [DecidableEq α] (A U : Finset α)
    (hU : U ⊆ A) (j k : ℕ) (hj : U.card = j) (hjk : j ≤ k) :
    ((A.powersetCard k).filter (fun Y => U ⊆ Y)).card = (A.card-j).choose (k-j) := by
  classical
  let S := (A.powersetCard k).filter (fun Y => U ⊆ Y)
  let T := (A \ U).powersetCard (k-j)
  have h := card_bij' (s := S) (t := T) (fun Y _ => Y \ U) (fun R _ => U ∪ R)
    ?_ ?_ ?_ ?_
  · rw [h,show T.card = (A.card-j).choose (k-j) by simp [T,card_sdiff_of_subset hU,hj]]
  · intro Y hY
    obtain ⟨hy,hUY⟩ := mem_filter.mp hY
    obtain ⟨hyA,hyk⟩ := mem_powersetCard.mp hy
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left U hyA,by rw [card_sdiff_of_subset hUY,hyk,hj]⟩
  · intro R hR
    obtain ⟨hr,hrc⟩ := mem_powersetCard.mp hR
    have hd : Disjoint U R := disjoint_left.mpr fun x hx hy => (mem_sdiff.mp (hr hy)).2 hx
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset hU (hr.trans sdiff_subset),by
      rw [card_union_of_disjoint hd,hj,hrc, Nat.add_sub_of_le hjk]⟩,subset_union_left⟩
  · intro Y hY
    exact union_sdiff_of_subset (mem_filter.mp hY).2
  · intro R hR
    have hr := (mem_powersetCard.mp hR).1
    ext x
    simp only [mem_sdiff,mem_union]
    have hh : x ∈ R → x ∉ U := fun hx => (mem_sdiff.mp (hr hx)).2
    tauto

/-- Uniformly filling a fixed-size retained subset to a central row
has the reverse law of choosing a uniform subrow of a uniform row. -/
theorem deleted_nested_slice_disintegration {α : Type*} [DecidableEq α] (A : Finset α)
    (j k : ℕ) (hjk : j ≤ k) (f : Finset α → Finset α → ℝ) :
    (𝔼 U ∈ A.powersetCard j, 𝔼 Y ∈ (A.powersetCard k).filter (fun Y => U ⊆ Y), f U Y) =
      𝔼 Y ∈ A.powersetCard k, 𝔼 U ∈ Y.powersetCard j, f U Y := by
  have hsub (Y : Finset α) (hY : Y ∈ A.powersetCard k) :
      ((A.powersetCard j).filter (fun U => U ⊆ Y)) = Y.powersetCard j := by
    ext U
    simp only [mem_filter,mem_powersetCard]
    obtain ⟨hy,hk⟩ := mem_powersetCard.mp hY
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hy,h.2⟩,h.1⟩⟩
  calc
    _ = 𝔼 Y ∈ A.powersetCard k, 𝔼 U ∈ (A.powersetCard j).filter (fun U => U ⊆ Y), f U Y := by
      refine expect_regular_incidence (A.powersetCard j) (A.powersetCard k) (fun U Y => U ⊆ Y)
        (c := (A.card-j).choose (k-j)) (d := k.choose j) ?_ ?_ f
      · intro U hU
        exact supersets_in_slice_card A U (mem_powersetCard.mp hU).1 j k (mem_powersetCard.mp hU).2 hjk
      · intro Y hY
        rw [hsub Y hY,card_powersetCard,(mem_powersetCard.mp hY).2]
    _ = _ := expect_congr rfl (fun Y hY => by rw [hsub Y hY])

end WindowTree
