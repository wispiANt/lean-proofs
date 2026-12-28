module

public import Joined.BoundaryMarkAvoidance

@[expose] public section

open Finset Window LastStretch WindowCompare

namespace WindowRanks

open Classical in
theorem probability_condition_avoid_marks (V W M : Finset ℕ) (hM : M ⊆ W)
    (k l : ℕ) (E : Finset ℕ × Finset ℕ → Prop) [DecidablePred E]
    (hSmall : (M.card : ℝ)*((l : ℝ)/W.card) ≤ 1/2) :
    density (V.powersetCard k ×ˢ (W \ M).powersetCard l) E ≤
      2*density (V.powersetCard k ×ˢ W.powersetCard l) E := by
  classical
  let S := V.powersetCard k ×ˢ W.powersetCard l
  let T := V.powersetCard k ×ˢ (W \ M).powersetCard l
  have hST : T = S.filter (fun X => Disjoint X.2 M) := by
    ext X
    simp only [T,S,mem_filter,mem_product,mem_powersetCard]
    constructor
    · rintro ⟨hX,hsub,hYc⟩
      exact ⟨⟨hX,hsub.trans sdiff_subset,hYc⟩,
        disjoint_left.mpr (fun x hx => (mem_sdiff.mp (hsub hx)).2)⟩
    · rintro ⟨⟨hX,hY,hYc⟩,hd⟩
      exact ⟨hX,fun x hx => mem_sdiff.mpr ⟨hY hx,fun h => disjoint_left.mp hd hx h⟩,hYc⟩
  have hBad : S.filter (fun X => ¬Disjoint X.2 M) = S \ T := by
    rw [hST]
    ext X
    simp only [mem_filter,mem_sdiff]
    tauto
  have hSub : T ⊆ S := by rw [hST]; exact filter_subset _ _
  have hCounts := product_mark_hit_bound V W M hM k l
  change density S (fun X => ¬Disjoint X.2 M) ≤ _ at hCounts
  have hC := hCounts.trans hSmall
  unfold density at hC
  rw [hBad,card_sdiff_of_subset hSub,Nat.cast_sub (card_le_card hSub)] at hC
  change density T E ≤ 2*density S E
  unfold density
  by_cases hS : S.card = 0
  · have hT : T.card = 0 := Nat.eq_zero_of_le_zero ((card_le_card hSub).trans hS.le)
    simp [hS,hT]
  have hS₀ : (0 : ℝ) < S.card := by exact_mod_cast Nat.pos_of_ne_zero hS
  have hCount : (S.card : ℝ) ≤ 2*T.card := by linarith only [(div_le_iff₀ hS₀).mp hC]
  have hT : (0 : ℝ) < T.card := by linarith only [hCount,hS₀]
  have hAcc : ((T.filter E).card : ℝ) ≤ (S.filter E).card := by
    exact_mod_cast card_le_card (filter_subset_filter _ hSub)
  calc
    _ ≤ ((S.filter E).card : ℝ)/T.card :=
      div_le_div_of_nonneg_right hAcc hT.le
    _ = 2*(((S.filter E).card : ℝ)/(2*T.card)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hS₀ hCount) (by norm_num)

open Classical in
theorem unmarked_projection_membership (V W M : Finset ℕ) (k l : ℕ)
    (D : Finset (Finset ℕ × Finset ℕ)) (X Y : Finset ℕ)
    (hX : X ∈ V.powersetCard k) (hY : Y ∈ (W \ M).powersetCard l) :
    (X,Y) ∈ markedProjection V W M k l 0 D ↔ (X,Y) ∈ D := by
  classical
  simp only [markedProjection,Nat.sub_zero,powersetCard_zero,mem_filter,mem_product,hX,hY,
    true_and,mem_singleton,exists_eq_left,union_empty]

open Classical in
theorem unmarked_left_link_bound (V W M : Finset ℕ) (hM : M ⊆ W) (k l x : ℕ)
    (hk : 0 < k) (hx : x ∈ V) (D : Finset (Finset ℕ × Finset ℕ))
    (hSmall : (M.card : ℝ)*((l : ℝ)/W.card) ≤ 1/2) :
    let E := markedProjection V W M k l 0 D
    let S := V.powersetCard k ×ˢ W.powersetCard l
    let T := V.powersetCard k ×ˢ (W \ M).powersetCard l
    density (T.filter (fun X => x ∈ X.1)) (· ∈ E) ≤
      2*density (S.filter (fun X => x ∈ X.1)) (· ∈ D) := by
  classical
  intro E S T
  have hK : k-1+1=k := by omega
  have H := product_slice_left_link V (W \ M) (k-1) l E x hx
  rw [hK] at H
  have H' := product_slice_left_link V W (k-1) l D x hx
  rw [hK] at H'
  let P (A : Finset ℕ × Finset ℕ) := (insert x A.1,A.2) ∈ D
  have HH := probability_condition_avoid_marks (V.erase x) W M hM (k-1) l P hSmall
  rw [product_deletion_event_density,product_deletion_event_density] at HH
  change density (T.filter (fun X => x ∈ X.1)) (· ∈ E) =
    partitionMean (V.erase x) (W \ M) (k-1) l (fun X Y => if (insert x X,Y) ∈ E then 1 else 0) at H
  rw [H,H']
  refine (partitionMean_mono ?_).trans HH
  -- Only extensions represented in the tagged slice contribute.
  intro X Y
  by_cases he : (insert x X,Y) ∈ E
  · have hh : (insert x X,Y) ∈ D := by
      have h' := (mem_filter.mp he).2
      obtain ⟨Z,hZ,hD⟩ := h'
      have hZ' : Z = ∅ := by simpa using hZ
      simpa [hZ'] using hD
    simp [he,P,hh]
  · simp only [he,ite_false,P]
    split_ifs <;> norm_num

open Classical in
theorem unmarked_right_link_bound (V W M : Finset ℕ) (hM : M ⊆ W) (k l y : ℕ)
    (hl : 0 < l) (hy : y ∈ W \ M) (D : Finset (Finset ℕ × Finset ℕ))
    (hSmall : (M.card : ℝ)*(((l-1 : ℕ) : ℝ)/(W.erase y).card) ≤ 1/2) :
    let E := markedProjection V W M k l 0 D
    let S := V.powersetCard k ×ˢ W.powersetCard l
    let T := V.powersetCard k ×ˢ (W \ M).powersetCard l
    density (T.filter (fun X => y ∈ X.2)) (· ∈ E) ≤
      2*density (S.filter (fun X => y ∈ X.2)) (· ∈ D) := by
  classical
  intro E S T
  have hL : l-1+1=l := by omega
  have H := product_slice_right_link V (W \ M) k (l-1) E y hy
  rw [hL] at H
  have H' := product_slice_right_link V W k (l-1) D y (mem_sdiff.mp hy).1
  rw [hL] at H'
  let P (A : Finset ℕ × Finset ℕ) := (A.1,insert y A.2) ∈ D
  have hM' : M ⊆ W.erase y := fun x hx =>
    mem_erase.mpr ⟨fun H => (mem_sdiff.mp hy).2 (H ▸ hx),hM hx⟩
  have hErase : (W \ M).erase y = W.erase y \ M := by ext x; simp; tauto
  have HH := probability_condition_avoid_marks V (W.erase y) M hM' k (l-1) P hSmall
  rw [product_deletion_event_density,product_deletion_event_density] at HH
  change density (T.filter (fun X => y ∈ X.2)) (· ∈ E) =
    partitionMean V ((W \ M).erase y) k (l-1) (fun X Y => if (X,insert y Y) ∈ E then 1 else 0) at H
  rw [H,H',hErase]
  refine (partitionMean_mono ?_).trans HH
  intro X Y
  by_cases he : (X,insert y Y) ∈ E
  · have hh : (X,insert y Y) ∈ D := by
      obtain ⟨Z,hZ,hD⟩ := (mem_filter.mp he).2
      have hZ' : Z = ∅ := by simpa using hZ
      simpa [hZ'] using hD
    simp [he,P,hh]
  · simp only [he,ite_false,P]
    split_ifs <;> norm_num

end WindowRanks
