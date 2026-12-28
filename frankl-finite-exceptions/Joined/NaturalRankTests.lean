module

public import Joined.CentralComplementLinks

@[expose] public section

open Finset Window WindowCompare

namespace WindowRanks

open Classical in
noncomputable def naturalRankFamily (a : Parameters) (V W : Finset ℕ) (D : Family a.n) (k l : ℕ) :
    Finset (Finset ℕ × Finset ℕ) :=
  (V.powersetCard k ×ˢ W.powersetCard l).filter (fun X => positionRow a.n (X.1 ∪ X.2) ∈ D)

theorem natural_rank_left_shift {a : Parameters} (m : ℕ) (hm : m ≤ a.n)
    (V W : Finset ℕ) (hV : ∀ z ∈ V, z < m) (hW : ∀ z ∈ W, m ≤ z ∧ z < a.n)
    (D : Family a.n) (hD : Shifted D) (k l : ℕ) :
    ∀ X Y, (X,Y) ∈ naturalRankFamily a V W D k l →
      ∀ x ∈ X, ∀ y ∈ V, y ∉ X → x < y →
        (insert y (X.erase x),Y) ∈ naturalRankFamily a V W D k l := by
  classical
  intro X Y hXY x hx y hy hyn hxy
  obtain ⟨hprod,hDXY⟩ := mem_filter.mp hXY
  obtain ⟨hX,hY⟩ := mem_product.mp hprod
  obtain ⟨hXs,hXc⟩ := mem_powersetCard.mp hX
  have hYs := (mem_powersetCard.mp hY).1
  have hxV := hXs hx
  have hxR := hV x hxV
  have hyR := hV y hy
  have hxY : x ∉ Y := fun hxY => not_le_of_gt hxR (hW x (hYs hxY)).1
  have hyY : y ∉ Y := fun hyY => not_le_of_gt hyR (hW y (hYs hyY)).1
  have hX' : (insert y (X.erase x)).card = k := by
    rw [card_insert_of_notMem (fun h => hyn (mem_erase.mp h).2),card_erase_add_one hx,hXc]
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hy ((erase_subset _ _).trans hXs),hX'⟩,hY⟩,?_⟩
  change positionRow a.n (insert y (X.erase x) ∪ Y) ∈ D
  rw [replace_inside_union hxY, positionRow_shift (n := a.n) (hxR.trans_le hm) (hyR.trans_le hm)]
  exact hD _ _ _ hDXY (mem_positionRow.mpr (mem_union_left _ hx))
    (fun h => (mem_union.mp (mem_positionRow.mp h)).elim hyn hyY) hxy

theorem natural_rank_right_shift {a : Parameters} (m : ℕ)
    (V W : Finset ℕ) (hV : ∀ z ∈ V, z < m) (hW : ∀ z ∈ W, m ≤ z ∧ z < a.n)
    (D : Family a.n) (hD : Shifted D) (k l : ℕ) :
    ∀ X Y, (X,Y) ∈ naturalRankFamily a V W D k l →
      ∀ x ∈ Y, ∀ y ∈ W, y ∉ Y → x < y →
        (X,insert y (Y.erase x)) ∈ naturalRankFamily a V W D k l := by
  classical
  intro X Y hXY x hx y hy hyn hxy
  obtain ⟨hprod,hDXY⟩ := mem_filter.mp hXY
  obtain ⟨hX,hY⟩ := mem_product.mp hprod
  obtain ⟨hYs,hYc⟩ := mem_powersetCard.mp hY
  have hXs := (mem_powersetCard.mp hX).1
  have hxR := hW x (hYs hx)
  have hyR := hW y hy
  have hxX : x ∉ X := fun hxX => not_le_of_gt (hV x (hXs hxX)) hxR.1
  have hyX : y ∉ X := fun hyX => not_le_of_gt (hV y (hXs hyX)) hyR.1
  have hY' : (insert y (Y.erase x)).card = l := by
    rw [card_insert_of_notMem (fun h => hyn (mem_erase.mp h).2),card_erase_add_one hx,hYc]
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨hX,mem_powersetCard.mpr
    ⟨insert_subset hy ((erase_subset _ _).trans hYs),hY'⟩⟩,?_⟩
  change positionRow a.n (X ∪ insert y (Y.erase x)) ∈ D
  rw [union_comm, replace_inside_union hxX, union_comm Y X, positionRow_shift hxR.2 hyR.2]
  exact hD _ _ _ hDXY (mem_positionRow.mpr (mem_union_right _ hx))
    (fun h => (mem_union.mp (mem_positionRow.mp h)).elim hyX hyn) hxy


theorem rank_pair_left_tagged_probability {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (D : Family a.n) (k l : ℕ) (hkl : k+l = a.d) (y : Fin b.m) :
    let S := productSlice b.m b.N k l
    let A := acceptedRankPairs b hm D k l
    density (S.filter (fun X => y ∈ X.1)) (· ∈ A) =
      rankLink b D ((k : ℤ)-b.K) (rankPairInside b hm y) := by
  classical
  intro S A
  let e : RowPair b.m b.N ↪ Row a.n := ⟨rankPairRow b hm,rankPairRow_injective b hm⟩
  let j : ℤ := (k : ℤ)-b.K
  have he : S.map e = b.rank j := by
    apply eq_of_subset_of_card_le
    · rintro X hX
      obtain ⟨P,hP,rfl⟩ := mem_map.mp hX
      exact rankPairRow_mem_rank b hm hkl hP
    · rw [card_map,rank_card b hm k l hkl]
      simp [S,productSlice,slice,card_product,card_powersetCard]
  have hey (X : RowPair b.m b.N) : rankPairInside b hm y ∈ e X ↔ y ∈ X.1 := by
    have h : rankPairInside b hm y ∈ initialSegment a.n b.m := orderEmbOfFin_mem _ _ _
    have he : rankPairInside b hm y ∈ rankPairRow b hm X ↔
        rankPairInside b hm y ∈ rankPairRow b hm X ∩ initialSegment a.n b.m := by simp [h]
    change rankPairInside b hm y ∈ rankPairRow b hm X ↔ _
    rw [he,rankPairRow_inside]
    exact mem_map' _
  have htag :
      (S.filter (fun X => y ∈ X.1)).map e =
        (b.rank j).filter (fun X => rankPairInside b hm y ∈ X) := by
    rw [← he,filter_map]
    have H : S.filter ((fun X => rankPairInside b hm y ∈ X) ∘ e) =
        S.filter (fun X => y ∈ X.1) := filter_congr (fun X _ => hey X)
    rw [H]
  unfold rankLink density
  change _ = ((b.rank j).filter (fun X => rankPairInside b hm y ∈ X ∧ X ∈ D)).card /
    (((b.rank j).filter (fun X => rankPairInside b hm y ∈ X)).card : ℝ)
  rw [← filter_filter,← htag,filter_map,card_map,card_map]
  have hPass : (S.filter (fun X => y ∈ X.1)).filter (· ∈ A) =
      (S.filter (fun X => y ∈ X.1)).filter ((· ∈ D) ∘ e) := by
    apply filter_congr
    intro X hX
    have hXS : X ∈ S := (mem_filter.mp hX).1
    simp [A,acceptedRankPairs,Function.comp_apply,e,show X ∈ productSlice b.m b.N k l from hXS]
  rw [hPass]

end WindowRanks
