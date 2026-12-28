module

public import Joined.BoundaryProtectedHits
public import Joined.MarkedRankProjection
public import Joined.MovedSliceTV

@[expose] public section

open Finset Window WindowCompare

namespace WindowRanks

open Classical in
theorem product_mark_hit_bound (V W M : Finset ℕ) (hM : M ⊆ W) (k l : ℕ) :
    let S := V.powersetCard k ×ˢ W.powersetCard l
    density S (fun X => ¬ Disjoint X.2 M) ≤ (M.card : ℝ)*((l : ℝ)/W.card) := by
  classical
  intro S
  have H : S.filter (fun X => ¬ Disjoint X.2 M) ⊆
      M.biUnion (fun y => S.filter (fun X => X ∈ S ∧ y ∈ X.2)) := by
    intro X hX
    obtain ⟨hXS,hm⟩ := mem_filter.mp hX
    obtain ⟨y,hyX,hyM⟩ := not_disjoint_iff.mp hm
    exact mem_biUnion.mpr ⟨y,hyM,mem_filter.mpr ⟨hXS,hXS,hyX⟩⟩
  have H' : ((S.filter (fun X => ¬ Disjoint X.2 M)).card : ℝ) ≤
      ∑ y ∈ M, ((S.filter (fun X => X ∈ S ∧ y ∈ X.2)).card : ℝ) := by
    exact_mod_cast ((card_le_card H).trans card_biUnion_le)
  have H'' := div_le_div_of_nonneg_right H' (Nat.cast_nonneg (α := ℝ) S.card)
  rw [sum_div] at H''
  unfold density
  refine H''.trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun y hy => by
    have H := accepted_right_tag_mass V W k l y (hM hy) S 1
    have hh : density (S.filter (fun X => y ∈ X.2)) (· ∈ S) ≤ 1 := by
      change density (S.filter (fun X => y ∈ X.2)) (· ∈ S) ≤ 1
      unfold density
      have h := card_filter_le (S.filter (fun X => y ∈ X.2)) (· ∈ S)
      exact div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg _)
    have h := H hh
    simpa only [one_mul,density] using h

/-- Removing the marks changes the density by at most their
inclusion mass in the original product slice. -/
theorem product_mark_avoidance_error (V W M : Finset ℕ) (hM : M ⊆ W) (k l : ℕ)
    (E : Finset ℕ × Finset ℕ → Prop) [DecidablePred E] :
    |density (V.powersetCard k ×ˢ W.powersetCard l) E -
      density (V.powersetCard k ×ˢ (W \ M).powersetCard l) E| ≤ (M.card : ℝ)*((l : ℝ)/W.card) := by
  classical
  let S := V.powersetCard k ×ˢ W.powersetCard l
  let T := V.powersetCard k ×ˢ (W \ M).powersetCard l
  have hST : T = S.filter (fun X => Disjoint X.2 M) := by
    ext X
    simp only [T,S,mem_filter,mem_product,mem_powersetCard]
    constructor
    · rintro ⟨hX,hsub,hYc⟩
      exact ⟨⟨hX,hsub.trans sdiff_subset,hYc⟩,
        disjoint_left.mpr (fun x hX => (mem_sdiff.mp (hsub hX)).2)⟩
    · rintro ⟨⟨hX,hY,hYc⟩,hd⟩
      exact ⟨hX,fun x hx => mem_sdiff.mpr ⟨hY hx,fun h => disjoint_left.mp hd hx h⟩,hYc⟩
  have hBad : S.filter (fun X => ¬ Disjoint X.2 M) = S \ T := by
    rw [hST]
    ext X
    simp only [mem_filter,mem_sdiff]
    tauto
  have hSub : T ⊆ S := by rw [hST]; exact filter_subset _ _
  have h := product_mark_hit_bound V W M hM k l
  change density S (fun X => ¬ Disjoint X.2 M) ≤ _ at h
  unfold density at h
  rw [hBad,card_sdiff_of_subset hSub,Nat.cast_sub (card_le_card hSub)] at h
  change |density S E-density T E| ≤ _
  by_cases hT : T.Nonempty
  · exact (density_subset_error S T hSub hT E).trans h
  · have he := not_nonempty_iff_eq_empty.mp hT
    rw [he] at h ⊢
    unfold density
    simp only [filter_empty,card_empty,Nat.cast_zero,zero_div,sub_zero,abs_of_nonneg
      (by positivity : 0 ≤ ((S.filter E).card : ℝ)/S.card)]
    simp only [card_empty,Nat.cast_zero,sub_zero] at h
    exact (div_le_div_of_nonneg_right (by exact_mod_cast card_filter_le S E) (Nat.cast_nonneg _)).trans h

end WindowRanks
