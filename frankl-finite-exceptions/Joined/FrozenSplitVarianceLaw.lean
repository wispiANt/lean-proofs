module

public import Joined.Inclusion
public import Joined.Tree.UniformIncidence
public import Joined.Window.Defs

@[expose] public section

open Finset Window Last.Lev
open scoped BigOperators

namespace WindowRanks

/-- Freezing the union of two disjoint draws of prescribed sizes gives the uniform
subsets of the aggregate as the conditional first draw. -/
theorem disjoint_union_disintegration {n k l : ℕ}
    (G : Row n → Row n → ℝ) :
    (𝔼 U ∈ slice n k, 𝔼 V ∈ Uᶜ.powersetCard l, G U V) =
    𝔼 A ∈ slice n (k+l), 𝔼 U ∈ A.powersetCard k, G U (A \ U) := by
  classical
  let S := slice n k
  let T := slice n (k+l)
  have hc (U : Row n) (hU : U ∈ S) :
      (T.filter (U ⊆ ·)).card = (n-k).choose l := by
    have hUk := (mem_powersetCard.mp hU).2
    simpa only [T,slice,Fintype.card_fin,card_univ,hUk,Nat.add_sub_cancel_left] using
      card_filter_powersetCard_subset U univ (k+l) (subset_univ _) (by omega)
  have hFiber (A : Row n) : S.filter (· ⊆ A) = A.powersetCard k := by
    ext X
    simp only [S,slice,mem_filter,mem_powersetCard,subset_univ,true_and,and_comm]
  have hd (A : Row n) (hA : A ∈ T) :
      (S.filter (· ⊆ A)).card = (k+l).choose k := by
    rw [hFiber,card_powersetCard,(mem_powersetCard.mp hA).2]
  have H := WindowTree.expect_regular_incidence S T (fun U A => U ⊆ A) hc hd
    (fun U A => G U (A \ U))
  simp only [hFiber] at H
  rw [← H]
  apply expect_congr rfl
  intro U hU
  have hUc := (mem_powersetCard.mp hU).2
  refine expect_nbij' (fun V => U ∪ V) (fun A => A \ U) ?_ ?_ ?_ ?_ ?_
  · intro V hV
    obtain ⟨hVb,hVk⟩ := mem_powersetCard.mp hV
    have hD := disjoint_compl_right.mono_right hVb
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
      rw [card_union_of_disjoint hD,hUc,hVk]⟩,subset_union_left⟩
  · intro A hA
    obtain ⟨hAt,hSub⟩ := mem_filter.mp hA
    exact mem_powersetCard.mpr ⟨by
      intro x hx
      exact mem_compl.mpr (mem_sdiff.mp hx).2,by
        rw [card_sdiff_of_subset hSub,(mem_powersetCard.mp hAt).2,hUc]
        omega⟩
  · intro V hV
    have hd := disjoint_compl_right.mono_right (mem_powersetCard.mp hV).1
    ext x
    simp only [mem_sdiff,mem_union]
    have ht : x ∈ V → x ∉ U := fun hv hu => disjoint_left.mp hd hu hv
    tauto
  · intro A hA
    exact union_sdiff_of_subset (mem_filter.mp hA).2
  · intro V hV
    congr 1
    have hd := disjoint_compl_right.mono_right (mem_powersetCard.mp hV).1
    ext x
    simp only [mem_sdiff,mem_union]
    have ht : x ∈ V → x ∉ U := fun hv hu => disjoint_left.mp hd hu hv
    tauto

/-- Equal-size disjoint draws are the case used for the central
projection variance. -/
theorem equal_disjoint_union_disintegration {n k : ℕ}
    (G : Row n → Row n → ℝ) :
    (𝔼 U ∈ slice n k, 𝔼 V ∈ Uᶜ.powersetCard k, G U V) =
    𝔼 A ∈ slice n (k+k), 𝔼 U ∈ A.powersetCard k, G U (A \ U) := by
  exact disjoint_union_disintegration G

/-- Averaging in the two possible orders preserves the uniform first-row
marginal after freezing the union. -/
theorem frozen_split_marginal {n k : ℕ} (hk : k+k ≤ n) (g : Row n → ℝ) :
    (𝔼 A ∈ slice n (k+k), 𝔼 U ∈ A.powersetCard k, g U) =
    𝔼 U ∈ slice n k, g U := by
  rw [← equal_disjoint_union_disintegration (fun U _ => g U)]
  apply expect_congr rfl
  intro U hU
  apply expect_const
  rw [powersetCard_nonempty,card_compl,Fintype.card_fin,(mem_powersetCard.mp hU).2]
  omega

/-- The two conditional split averages on a fixed aggregate are equal. -/
theorem frozen_split_sum_mean {n k : ℕ} (A : Row n) (hA : A.card = k+k)
    (g : Row n → ℝ) :
    (Finset.expect (A.powersetCard k) (fun U : Row n => g U + g (A \ U))) = 2*WindowSlices.inclusionMean k g A := by
  classical
  have h : (𝔼 U ∈ A.powersetCard k, g (A \ U)) = 𝔼 U ∈ A.powersetCard k, g U := by
    refine expect_nbij' (fun U : Row n => A \ U) (fun U : Row n => A \ U) ?_ ?_ ?_ ?_ ?_
    · intro U hU
      obtain ⟨hSub,hUk⟩ := mem_powersetCard.mp hU
      exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset hSub,hA,hUk]; omega⟩
    · intro U hU
      obtain ⟨hSub,hUk⟩ := mem_powersetCard.mp hU
      exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset hSub,hA,hUk]; omega⟩
    · exact fun U hU => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hU).1
    · exact fun U hU => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hU).1
    · exact fun _ _ => rfl
  rw [expect_add_distrib,h]
  exact (two_mul _).symm

end WindowRanks
