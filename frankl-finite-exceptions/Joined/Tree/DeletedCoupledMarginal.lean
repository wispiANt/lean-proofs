module

public import Joined.Tree.DeletedCountSlices

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace WindowTree

/-- The number of original retained labels and the number of
deleted labels sum to the original row size. -/
theorem deleted_count_parts {α : Type*} [DecidableEq α] (A D X : Finset α)
    (hAD : Disjoint A D) (k : ℕ) (hX : X ∈ (A∪D).powersetCard k) :
    (X∩A).card ≤ k ∧ k-(X∩A).card = (X∩D).card ∧ k-(X∩A).card ≤ D.card := by
  obtain ⟨hsub,hk⟩ := mem_powersetCard.mp hX
  have hd : Disjoint (X∩A) (X∩D) := hAD.mono inter_subset_right inter_subset_right
  have h := card_union_of_disjoint hd
  rw [← inter_union_distrib_left,inter_eq_left.mpr hsub,hk] at h
  have hd := card_le_card (@inter_subset_right α _ X D)
  omega

private theorem expect_count_group {α : Type*} [DecidableEq α] (S : Finset α) (j : α → ℕ)
    (f : α → ℝ) :
    (𝔼 x ∈ S, 𝔼 y ∈ S.filter (fun y => j y = j x), f y) = 𝔼 x ∈ S, f x := by
  classical
  let T n := S.filter (fun y => j y = n)
  have hC (n : ℕ) (hn : n ∈ S.image j) : (((T n).card : ℝ)) ≠ 0 := by
    obtain ⟨x,hx,he⟩ := mem_image.mp hn
    exact_mod_cast (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,he⟩⟩).ne'
  simp only [expect_eq_sum_div_card]
  change (∑ x ∈ S, (∑ y ∈ T (j x), f y)/(T (j x)).card)/(S.card : ℝ) =
    (∑ x ∈ S, f x)/(S.card : ℝ)
  rw [← sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem j hx) (f := fun x =>
      (∑ y ∈ T (j x),f y)/(T (j x)).card)]
  congr 1
  calc
    _ = ∑ n ∈ S.image j, ∑ x ∈ T n, (∑ y ∈ T n, f y)/(T n).card := by
      refine sum_congr rfl fun n _ => sum_congr rfl fun x hx => ?_
      rw [(mem_filter.mp hx).2]
    _ = ∑ n ∈ S.image j, ∑ y ∈ T n, f y := by
      refine sum_congr rfl fun n hn => ?_
      rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (hC n hn)]
    _ = _ := sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem j hx) f

/-- The filled-row coupling has the original row marginal. Draw the
retained count from the original slice, fill a uniform surviving row,
then choose the reserved subrows conditional on that count. -/
theorem deleted_filled_original_marginal {α : Type*} [DecidableEq α] (A D : Finset α)
    (hAD : Disjoint A D) (k : ℕ) (hk : k ≤ A.card) (f : Finset α → ℝ) :
    let S := (A∪D).powersetCard k
    let j X := (X∩A).card
    (𝔼 X ∈ S, 𝔼 Y ∈ A.powersetCard k, 𝔼 U ∈ Y.powersetCard (j X),
      𝔼 V ∈ D.powersetCard (k-j X), f (U∪V)) = 𝔼 X ∈ S, f X := by
  intro S j
  refine (expect_congr rfl ?_).trans (expect_count_group S j f)
  intro X hX
  have hpart := deleted_count_parts A D X hAD k hX
  rw [← deleted_nested_slice_disintegration A (j X) k hpart.1]
  have hne (U : Finset α) (hU : U ∈ A.powersetCard (j X)) :
      ((A.powersetCard k).filter (fun Y => U ⊆ Y)).Nonempty := by
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hU
    obtain ⟨V,hV⟩ := powersetCard_nonempty.mpr
      (show k-j X ≤ (A \ U).card by rw [card_sdiff_of_subset hsub,hcard]; omega)
    obtain ⟨hVA,hVc⟩ := mem_powersetCard.mp hV
    have hd : Disjoint U V := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hVA hy)).2 hx
    refine ⟨U∪V,mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨union_subset hsub (hVA.trans sdiff_subset),?_⟩,subset_union_left⟩⟩
    rw [card_union_of_disjoint hd,hcard,hVc,Nat.add_sub_of_le hpart.1]
  trans 𝔼 U ∈ A.powersetCard (j X), 𝔼 V ∈ D.powersetCard (k-j X), f (U∪V)
  · exact expect_congr rfl fun U hU => expect_const (hne U hU) _
  · exact (deleted_row_conditioned_count A D hAD (j X) k hpart.1 f).symm

end WindowTree
