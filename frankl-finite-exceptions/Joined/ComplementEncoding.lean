module

public import Joined.ArcRows
public import Joined.ShortRankTargets

@[expose] public section

open Finset Window

namespace WindowRanks

noncomputable def complementInside {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (Z : RowPair b.m b.N) : Finset ℕ :=
  Z.1ᶜ.map ((rankPairInside b hm).trans Fin.valEmbedding)

noncomputable def complementOutside {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (Z : RowPair b.m b.N) : Finset ℕ :=
  Z.2ᶜ.map ((rankPairOutside b hm).trans Fin.valEmbedding)

open Classical in
noncomputable def complementAccepted {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (Z : RowPair b.m b.N) (D : Family a.n) (k l : ℕ) :
    Finset (Finset ℕ × Finset ℕ) :=
  ((complementInside b hm Z).powersetCard k ×ˢ (complementOutside b hm Z).powersetCard l).filter
    (fun X => positionRow a.n (X.1 ∪ X.2) ∈ D)

noncomputable def complementPairEmbedding {a : Parameters} (b : Split a) (hm : b.m ≤ a.n) :
    RowPair b.m b.N ↪ Finset ℕ × Finset ℕ :=
  ⟨fun X => (X.1.map ((rankPairInside b hm).trans Fin.valEmbedding),
    X.2.map ((rankPairOutside b hm).trans Fin.valEmbedding)), by
    intro X Y h
    have h₁ := congrArg (Prod.fst : Finset ℕ × Finset ℕ → _) h
    have h₂ := congrArg (Prod.snd : Finset ℕ × Finset ℕ → _) h
    exact Prod.ext (map_injective _ h₁) (map_injective _ h₂)⟩

theorem complementPairRow {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (X : RowPair b.m b.N) :
    positionRow a.n ((complementPairEmbedding b hm X).1 ∪ (complementPairEmbedding b hm X).2) =
      rankPairRow b hm X := by
  ext z
  rw [mem_positionRow]
  change (z.val ∈ X.1.map ((rankPairInside b hm).trans Fin.valEmbedding) ∪
    X.2.map ((rankPairOutside b hm).trans Fin.valEmbedding)) ↔
    z ∈ X.1.map (rankPairInside b hm) ∪ X.2.map (rankPairOutside b hm)
  simp only [mem_union, mem_map, Function.Embedding.trans_apply]
  constructor
  · rintro (⟨x,hx,he⟩ | ⟨x,hx,he⟩)
    · exact Or.inl ⟨x,hx,Fin.ext he⟩
    · exact Or.inr ⟨x,hx,Fin.ext he⟩
  · rintro (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
    · exact Or.inl ⟨x,hx,rfl⟩
    · exact Or.inr ⟨x,hx,rfl⟩

theorem complement_product_map {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (Z : RowPair b.m b.N) (k l : ℕ) :
    ((productSlice b.m b.N k l).filter (PartDisjoint Z)).map (complementPairEmbedding b hm) =
      (complementInside b hm Z).powersetCard k ×ˢ (complementOutside b hm Z).powersetCard l := by
  classical
  have he : (productSlice b.m b.N k l).filter (PartDisjoint Z) =
      Z.1ᶜ.powersetCard k ×ˢ Z.2ᶜ.powersetCard l := by
    ext X
    simp [productSlice, slice, PartDisjoint, mem_powersetCard, disjoint_left, subset_iff]
    aesop
  rw [he, complementInside, complementOutside, powersetCard_map, powersetCard_map]
  ext X
  constructor
  · intro h
    obtain ⟨Y,hY,rfl⟩ := mem_map.mp h
    obtain ⟨h₁,h₂⟩ := mem_product.mp hY
    exact mem_product.mpr ⟨mem_map_of_mem _ h₁,mem_map_of_mem _ h₂⟩
  · intro h
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    obtain ⟨P,hP,hPX⟩ := mem_map.mp h₁
    obtain ⟨Q,hQ,hQX⟩ := mem_map.mp h₂
    exact mem_map.mpr ⟨(P,Q),mem_product.mpr ⟨hP,hQ⟩,Prod.ext hPX hQX⟩

/-- The missing density in the complement kernel is the missing density
of the actual rank family on the surviving labels. -/
theorem complement_accepted_missing_eq {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (Z : RowPair b.m b.N) (D : Family a.n) (k l : ℕ) :
    density ((complementInside b hm Z).powersetCard k ×ˢ (complementOutside b hm Z).powersetCard l)
      (· ∉ complementAccepted b hm Z D k l) =
        density ((productSlice b.m b.N k l).filter (PartDisjoint Z))
          (· ∉ acceptedRankPairs b hm D k l) := by
  classical
  let S := (productSlice b.m b.N k l).filter (PartDisjoint Z)
  let E := complementPairEmbedding b hm
  let A := acceptedRankPairs b hm D k l
  let B := complementAccepted b hm Z D k l
  have hs : S.map E =
      (complementInside b hm Z).powersetCard k ×ˢ (complementOutside b hm Z).powersetCard l :=
    complement_product_map b hm Z k l
  have hPass (X : RowPair b.m b.N) (hX : X ∈ S) : E X ∈ B ↔ X ∈ A := by
    have hX' := mem_map_of_mem E hX
    rw [hs] at hX'
    have hX'' := (mem_filter.mp hX).1
    simp only [A,B,acceptedRankPairs,complementAccepted,mem_filter,hX',hX'',true_and]
    rw [complementPairRow b hm]
  rw [← hs]
  change density (S.map E) (· ∉ B) = _
  unfold density
  rw [filter_map,card_map,card_map]
  have h : S.filter ((fun x => x ∉ B) ∘ E) = S.filter (· ∉ A) := by
    ext X
    simp only [mem_filter,Function.comp_apply]
    exact and_congr_right fun hX => not_congr (hPass X hX)
  rw [h]

/-- The complement partitions the unused real labels into the two parts. -/
theorem complement_covers_unused {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (Z : RowPair b.m b.N) (x : Fin a.n) :
    x ∉ rankPairRow b hm Z → x.val ∈ complementInside b hm Z ∪ complementOutside b hm Z := by
  intro hx
  obtain ⟨R,hR⟩ := rankPairRow_surjective b hm ({x} : Row a.n)
  have hRx : x ∈ rankPairRow b hm R := hR ▸ mem_singleton_self x
  rcases mem_union.mp hRx with hi | ho
  · obtain ⟨i,_,he⟩ := mem_map.mp hi
    have hiZ : i ∉ Z.1 := fun hz => hx (mem_union_left _
      (mem_map.mpr ⟨i,hz,he⟩))
    exact mem_union_left _ (mem_map.mpr ⟨i,mem_compl.mpr hiZ,congrArg Fin.val he⟩)
  · obtain ⟨i,_,he⟩ := mem_map.mp ho
    have hiZ : i ∉ Z.2 := fun hz => hx (mem_union_right _
      (mem_map.mpr ⟨i,hz,he⟩))
    exact mem_union_right _ (mem_map.mpr ⟨i,mem_compl.mpr hiZ,congrArg Fin.val he⟩)

theorem complement_inside_label {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (Z : RowPair b.m b.N) (x : ℕ) (hx : x ∈ complementInside b hm Z) : x < b.m := by
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  exact mem_initialSegment.mp (orderEmbOfFin_mem _ _ _)

theorem complement_outside_label {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (Z : RowPair b.m b.N) (x : ℕ) (hx : x ∈ complementOutside b hm Z) :
    b.m ≤ x ∧ x < a.n := by
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  have he : (rankPairOutside b hm i) ∈ (initialSegment a.n b.m)ᶜ :=
    orderEmbOfFin_mem _ _ _
  have h := mem_compl.mp he
  exact ⟨Nat.le_of_not_gt (fun hh => h (mem_initialSegment.mpr hh)),
    (rankPairOutside b hm i).isLt⟩

theorem positionRow_shift {n : ℕ} {S : Finset ℕ} {x y : ℕ}
    (hx : x < n) (hy : y < n) :
    positionRow n (insert y (S.erase x)) =
      rightShift (positionRow n S) ⟨x,hx⟩ ⟨y,hy⟩ := by
  ext z
  simp only [mem_positionRow, rightShift, mem_insert, mem_erase]
  constructor
  · rintro (he | ⟨hn,hz⟩)
    · exact Or.inl (Fin.ext he)
    · exact Or.inr ⟨fun he => hn (congrArg Fin.val he),hz⟩
  · rintro (he | ⟨hn,hz⟩)
    · exact Or.inl (congrArg Fin.val he)
    · exact Or.inr ⟨fun he => hn (Fin.ext he),hz⟩

theorem replace_inside_union {X Y : Finset ℕ} {x y : ℕ} (hx : x ∉ Y) :
    insert y (X.erase x) ∪ Y = insert y ((X ∪ Y).erase x) := by
  ext z
  simp only [mem_union, mem_insert, mem_erase]
  by_cases h : z = x
  · subst z
    simp [hx]
  · simp [h,or_assoc]

theorem complement_left_shift {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (Z : RowPair b.m b.N) (D : Family a.n) (hD : Shifted D) (k l : ℕ) :
    ∀ X Y, (X,Y) ∈ complementAccepted b hm Z D k l →
      ∀ x ∈ X, ∀ y ∈ complementInside b hm Z, y ∉ X → x < y →
        (insert y (X.erase x),Y) ∈ complementAccepted b hm Z D k l := by
  classical
  intro X Y hXY x hx y hy hyn hxy
  obtain ⟨hprod,hDXY⟩ := mem_filter.mp hXY
  obtain ⟨hX,hY⟩ := mem_product.mp hprod
  obtain ⟨hXs,hXc⟩ := mem_powersetCard.mp hX
  have hYs := (mem_powersetCard.mp hY).1
  let V := complementInside b hm Z
  let W := complementOutside b hm Z
  have hxV := hXs hx
  have hxR := complement_inside_label b hm Z x hxV
  have hyR := complement_inside_label b hm Z y hy
  have hxY : x ∉ Y := fun hxY => not_le_of_gt hxR (complement_outside_label b hm Z x (hYs hxY)).1
  have hyY : y ∉ Y := fun hyY => not_le_of_gt hyR (complement_outside_label b hm Z y (hYs hyY)).1
  have hX' : (insert y (X.erase x)).card = k := by
    rw [card_insert_of_notMem (fun h => hyn (mem_erase.mp h).2),card_erase_add_one hx,hXc]
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hy ((erase_subset _ _).trans hXs),hX'⟩,hY⟩,?_⟩
  change positionRow a.n (insert y (X.erase x) ∪ Y) ∈ D
  rw [replace_inside_union hxY, positionRow_shift (n := a.n) (hxR.trans_le hm) (hyR.trans_le hm)]
  exact hD _ _ _ hDXY (mem_positionRow.mpr (mem_union_left _ hx))
    (fun h => (mem_union.mp (mem_positionRow.mp h)).elim hyn hyY) hxy

theorem complement_right_shift {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (Z : RowPair b.m b.N) (D : Family a.n) (hD : Shifted D) (k l : ℕ) :
    ∀ X Y, (X,Y) ∈ complementAccepted b hm Z D k l →
      ∀ x ∈ Y, ∀ y ∈ complementOutside b hm Z, y ∉ Y → x < y →
        (X,insert y (Y.erase x)) ∈ complementAccepted b hm Z D k l := by
  classical
  intro X Y hXY x hx y hy hyn hxy
  obtain ⟨hprod,hDXY⟩ := mem_filter.mp hXY
  obtain ⟨hX,hY⟩ := mem_product.mp hprod
  obtain ⟨hYs,hYc⟩ := mem_powersetCard.mp hY
  have hXs := (mem_powersetCard.mp hX).1
  have hxR := complement_outside_label b hm Z x (hYs hx)
  have hyR := complement_outside_label b hm Z y hy
  have hxX : x ∉ X := fun hxX => not_le_of_gt (complement_inside_label b hm Z x (hXs hxX)) hxR.1
  have hyX : y ∉ X := fun hyX => not_le_of_gt (complement_inside_label b hm Z y (hXs hyX)) hyR.1
  have hY' : (insert y (Y.erase x)).card = l := by
    rw [card_insert_of_notMem (fun h => hyn (mem_erase.mp h).2),card_erase_add_one hx,hYc]
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨hX,mem_powersetCard.mpr
    ⟨insert_subset hy ((erase_subset _ _).trans hYs),hY'⟩⟩,?_⟩
  change positionRow a.n (X ∪ insert y (Y.erase x)) ∈ D
  rw [union_comm, replace_inside_union hxX, union_comm Y X, positionRow_shift hxR.2 hyR.2]
  exact hD _ _ _ hDXY (mem_positionRow.mpr (mem_union_right _ hx))
    (fun h => (mem_union.mp (mem_positionRow.mp h)).elim hyX hyn) hxy

theorem rankPairRow_loss_size {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (X Y : RowPair b.m b.N) :
    (rankPairRow b hm Y \ rankPairRow b hm X).card =
      (Y.1 \ X.1).card + (Y.2 \ X.2).card := by
  let U := initialSegment a.n b.m
  let E := rankPairRow b hm Y \ rankPairRow b hm X
  have h₁ : E ∩ U = (Y.1 \ X.1).map (rankPairInside b hm) := by
    have he : E ∩ U = (rankPairRow b hm Y ∩ U) \ (rankPairRow b hm X ∩ U) := by
      ext x; simp only [E,mem_sdiff,mem_inter]; tauto
    rw [he, rankPairRow_inside, rankPairRow_inside, Finset.map_sdiff]
  have h₂ : E \ U = (Y.2 \ X.2).map (rankPairOutside b hm) := by
    have he : E \ U = (rankPairRow b hm Y \ U) \ (rankPairRow b hm X \ U) := by
      ext x; simp only [E,mem_sdiff]; tauto
    rw [he, rankPairRow_outside, rankPairRow_outside, Finset.map_sdiff]
  have h := card_sdiff_add_card_inter E U
  rw [h₁,h₂,card_map,card_map,add_comm] at h
  exact h.symm

theorem complement_inside_card {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (Z : RowPair b.m b.N) : (complementInside b hm Z).card = b.m-Z.1.card := by
  unfold complementInside
  rw [card_map,card_compl,Fintype.card_fin]

theorem complement_outside_card {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (Z : RowPair b.m b.N) : (complementOutside b hm Z).card = b.N-Z.2.card := by
  unfold complementOutside
  rw [card_map,card_compl,Fintype.card_fin]

theorem pairTargetUnion_card {m n h k l : ℕ} (Y : Fin h → RowPair m n)
    (hY : ∀ i, Y i ∈ productSlice m n k l) (hDis : ∀ i j, i ≠ j → PartDisjoint (Y i) (Y j)) :
    (pairTargetUnion Y).1.card = h*k ∧ (pairTargetUnion Y).2.card = h*l := by
  constructor
  · change (univ.biUnion fun i => (Y i).1).card = _
    rw [card_biUnion]
    · simp [fun i => (mem_powersetCard.mp (mem_product.mp (hY i)).1).2]
    · intro i _ j _ hij
      exact (hDis i j hij).1
  · change (univ.biUnion fun i => (Y i).2).card = _
    rw [card_biUnion]
    · simp [fun i => (mem_powersetCard.mp (mem_product.mp (hY i)).2).2]
    · intro i _ j _ hij
      exact (hDis i j hij).2

end WindowRanks
