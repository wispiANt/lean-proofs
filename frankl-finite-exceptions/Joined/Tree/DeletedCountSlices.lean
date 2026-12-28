module

public import Joined.Tree.DeletedNestedSlices

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace WindowTree

/-- At a fixed retained count, the original row is the union of
independent uniform retained and deleted subsets. -/
theorem deleted_row_conditioned_count {α : Type*} [DecidableEq α]
    (A D : Finset α) (hAD : Disjoint A D) (j k : ℕ) (hjk : j ≤ k)
    (f : Finset α → ℝ) :
    (𝔼 X ∈ ((A∪D).powersetCard k).filter (fun X => (X∩A).card = j), f X) =
      𝔼 U ∈ A.powersetCard j, 𝔼 V ∈ D.powersetCard (k-j), f (U∪V) := by
  classical
  let S := ((A∪D).powersetCard k).filter (fun X => (X∩A).card = j)
  let T := A.powersetCard j ×ˢ D.powersetCard (k-j)
  have hpart (X : Finset α) (hX : X ⊆ A∪D) : X∩D = X \ A := by
    ext x
    simp only [mem_inter,mem_sdiff]
    exact and_congr_right (fun hx => ⟨fun hd ha => disjoint_left.mp hAD ha hd,
      fun ha => (mem_union.mp (hX hx)).resolve_left ha⟩)
  have hparts (U V : Finset α) (hU : U ⊆ A) (hV : V ⊆ D) :
      (U∪V)∩A = U ∧ (U∪V)∩D = V := by
    constructor
    · rw [union_inter_distrib_right,inter_eq_left.mpr hU,
        disjoint_iff_inter_eq_empty.mp (hAD.symm.mono_left hV),union_empty]
    · rw [union_inter_distrib_right,inter_eq_left.mpr hV,
        disjoint_iff_inter_eq_empty.mp (hAD.mono_left hU),empty_union]
  rw [← expect_product (f := fun P : Finset α × Finset α => f (P.1∪P.2))]
  refine expect_bij' (fun X _ => (X∩A,X∩D)) (fun P _ => P.1∪P.2) ?_ ?_ ?_ ?_ ?_
  · intro X hX
    obtain ⟨hX,hj⟩ := mem_filter.mp hX
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hX
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,hj⟩,mem_powersetCard.mpr ⟨inter_subset_right,?_⟩⟩
    rw [hpart X hsub]
    have he : X \ A = X \ (X∩A) := by ext x; simp only [mem_sdiff,mem_inter]; tauto
    rw [he,card_sdiff_of_subset inter_subset_left,hcard,hj]
  · intro P hP
    obtain ⟨hU,hV⟩ := mem_product.mp hP
    obtain ⟨hU,hj⟩ := mem_powersetCard.mp hU
    obtain ⟨hV,hk⟩ := mem_powersetCard.mp hV
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset_union hU hV,?_⟩,?_⟩
    · rw [card_union_of_disjoint (hAD.mono hU hV),hj,hk,Nat.add_sub_of_le hjk]
    · rw [(hparts _ _ hU hV).1,hj]
  · intro X hX
    exact (inter_union_distrib_left X A D).symm.trans (inter_eq_left.mpr (mem_powersetCard.mp (mem_filter.mp hX).1).1)
  · intro P hP
    obtain ⟨hU,hV⟩ := mem_product.mp hP
    obtain ⟨h₁,h₂⟩ := hparts _ _ (mem_powersetCard.mp hU).1 (mem_powersetCard.mp hV).1
    exact Prod.ext h₁ h₂
  · intro X hX
    exact congrArg f ((inter_union_distrib_left X A D).symm.trans
      (inter_eq_left.mpr (mem_powersetCard.mp (mem_filter.mp hX).1).1)).symm

/-- The mean retained count is proportional to the number of
surviving labels, exactly with the original population denominator. -/
theorem deleted_retained_count_mean {α : Type*} [DecidableEq α] (A D : Finset α)
    (hAD : Disjoint A D) (k : ℕ) (hk : k ≤ (A∪D).card) :
    (𝔼 X ∈ (A∪D).powersetCard k, ((X∩A).card : ℝ)) =
      (k : ℝ)*A.card/(A.card+D.card) := by
  classical
  have hc (X : Finset α) : ((X∩A).card : ℝ) = ∑ y ∈ A, if y ∈ X then 1 else 0 := by
    rw [sum_boole,filter_mem_eq_inter,inter_comm]
  simp_rw [hc,expect_sum_comm]
  have h (y : α) (hy : y ∈ A) : (𝔼 X ∈ (A∪D).powersetCard k, if y ∈ X then (1 : ℝ) else 0) =
      (k : ℝ)/(A.card+D.card) := by
    simpa only [smean,card_union_of_disjoint hAD,Nat.cast_add] using smean_mem hk (mem_union_left D hy)
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul]
  ring

end WindowTree
