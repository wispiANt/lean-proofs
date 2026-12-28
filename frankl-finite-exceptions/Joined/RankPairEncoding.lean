module

public import Joined.Window.Ranks

@[expose] public section

open Finset Window

namespace WindowRanks

/-- The two ground sets of a rank, encoded in increasing order. -/
noncomputable def rankPairInside {a : Parameters} (b : Split a) (hm : b.m ≤ a.n) :
    Fin b.m ↪ Fin a.n :=
  ((initialSegment a.n b.m).orderEmbOfFin (card_initialSegment hm)).toEmbedding

noncomputable def rankPairOutside {a : Parameters} (b : Split a) (hm : b.m ≤ a.n) :
    Fin b.N ↪ Fin a.n :=
  (((initialSegment a.n b.m)ᶜ).orderEmbOfFin (by
    rw [card_compl, Fintype.card_fin, card_initialSegment hm]
    rfl)).toEmbedding

noncomputable def rankPairRow {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (X : RowPair b.m b.N) : Row a.n :=
  X.1.map (rankPairInside b hm) ∪ X.2.map (rankPairOutside b hm)

private theorem mapped_ground_card_eq {m n k : ℕ} (V : Finset (Fin n)) (hV : V.card = m) :
    (slice m k).map (mapEmbedding (V.orderEmbOfFin hV).toEmbedding).toEmbedding = V.powersetCard k := by
  unfold slice
  rw [← powersetCard_map, map_orderEmbOfFin_univ]

private theorem map_rankPairInside {a : Parameters} (b : Split a) (hm : b.m ≤ a.n) (k : ℕ) :
    (slice b.m k).map (mapEmbedding (rankPairInside b hm)).toEmbedding =
      (initialSegment a.n b.m).powersetCard k :=
  mapped_ground_card_eq (initialSegment a.n b.m) (card_initialSegment hm)

private theorem map_rankPairOutside {a : Parameters} (b : Split a) (hm : b.m ≤ a.n) (l : ℕ) :
    (slice b.N l).map (mapEmbedding (rankPairOutside b hm)).toEmbedding =
      (initialSegment a.n b.m)ᶜ.powersetCard l :=
  mapped_ground_card_eq ((initialSegment a.n b.m)ᶜ) (by
    rw [card_compl, Fintype.card_fin, card_initialSegment hm]
    rfl)

/-- The row used by the target coupling has exactly the given two part
sizes. This also covers an empty row part. -/
theorem rankPairRow_mem_rank {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    {k l : ℕ} (hd : k+l = a.d) {X : RowPair b.m b.N} (hX : X ∈ productSlice b.m b.N k l) :
    rankPairRow b hm X ∈ b.rank ((k : ℤ) - b.K) := by
  let I := initialSegment a.n b.m
  let A := X.1.map (rankPairInside b hm)
  let B := X.2.map (rankPairOutside b hm)
  have hA : A ∈ I.powersetCard k := by
    rw [← map_rankPairInside b hm k]
    exact mem_map_of_mem _ (mem_product.mp hX).1
  have hB : B ∈ Iᶜ.powersetCard l := by
    rw [← map_rankPairOutside b hm l]
    exact mem_map_of_mem _ (mem_product.mp hX).2
  obtain ⟨ha,ha'⟩ := mem_powersetCard.mp hA
  obtain ⟨hb,hb'⟩ := mem_powersetCard.mp hB
  have hdj : Disjoint A B := disjoint_compl_right.mono ha hb
  have he : (A ∪ B) ∩ I = A := by
    rw [union_inter_distrib_right, inter_eq_left.mpr ha,
      disjoint_iff_inter_eq_empty.mp ((show Disjoint Iᶜ I from disjoint_compl_left).mono_left hb),
      union_empty]
  refine mem_filter.mpr ⟨mem_slice.mpr ?_, ?_⟩
  · change (A ∪ B).card = a.d
    rw [card_union_of_disjoint hdj,ha',hb',hd]
  · change (((A ∪ B) ∩ I).card : ℤ) - b.K = (k : ℤ) - b.K
    rw [he,ha']

/-- The product-slice test of an accepted row has exactly the acceptance
density at the intended rank, so its uniform conditional cost uses p_j. -/
theorem rankPairRow_density {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (k l : ℕ) (hd : k+l = a.d) (D : Family a.n) :
    density (productSlice b.m b.N k l) (fun X => rankPairRow b hm X ∈ D) =
      b.p D ((k : ℤ) - b.K) := by
  classical
  let I := initialSegment a.n b.m
  let e := rankPairInside b hm
  let f := rankPairOutside b hm
  have hnum : ((productSlice b.m b.N k l).filter (fun X => rankPairRow b hm X ∈ D)).card =
      ((b.rank ((k : ℤ) - b.K)).filter (· ∈ D)).card := by
    have h := sum_rank b k l hd (fun X => if X ∈ D then (1 : ℕ) else 0)
    rw [sum_product] at h
    rw [← map_rankPairInside b hm k, ← map_rankPairOutside b hm l] at h
    simp only [sum_map, mapEmbedding_apply] at h
    change (∑ X ∈ b.rank ((k : ℤ) - b.K), if X ∈ D then (1 : ℕ) else 0) =
      ∑ X ∈ slice b.m k, ∑ Y ∈ slice b.N l,
        if rankPairRow b hm (X,Y) ∈ D then (1 : ℕ) else 0 at h
    rw [← sum_product (slice b.m k) (slice b.N l)
      (fun Z => if rankPairRow b hm Z ∈ D then (1 : ℕ) else 0)] at h
    rw [← sum_filter, ← sum_filter] at h
    simpa [productSlice] using h.symm
  unfold density Split.p
  rw [hnum, rank_card b hm k l hd]
  simp [productSlice, slice, card_product, card_powersetCard, filter_mem_eq_inter]

theorem rankPairRow_inside {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (X : RowPair b.m b.N) :
    rankPairRow b hm X ∩ initialSegment a.n b.m = X.1.map (rankPairInside b hm) := by
  have hA : X.1.map (rankPairInside b hm) ⊆ initialSegment a.n b.m := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact orderEmbOfFin_mem _ _ _
  have hB : X.2.map (rankPairOutside b hm) ⊆ (initialSegment a.n b.m)ᶜ := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact orderEmbOfFin_mem _ _ _
  unfold rankPairRow
  rw [union_inter_distrib_right, inter_eq_left.mpr hA,
    disjoint_iff_inter_eq_empty.mp (disjoint_compl_left.mono_left hB), union_empty]

theorem rankPairRow_outside {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (X : RowPair b.m b.N) :
    rankPairRow b hm X \ initialSegment a.n b.m = X.2.map (rankPairOutside b hm) := by
  have hA : X.1.map (rankPairInside b hm) ⊆ initialSegment a.n b.m := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact orderEmbOfFin_mem _ _ _
  have hB : X.2.map (rankPairOutside b hm) ⊆ (initialSegment a.n b.m)ᶜ := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact orderEmbOfFin_mem _ _ _
  unfold rankPairRow
  ext x
  simp only [mem_sdiff, mem_union]
  constructor
  · rintro ⟨hx,hnot⟩
    exact hx.resolve_left (fun h => hnot (hA h))
  · intro h
    exact ⟨Or.inr h, mem_compl.mp (hB h)⟩

theorem rankPairRow_injective {a : Parameters} (b : Split a) (hm : b.m ≤ a.n) :
    Function.Injective (rankPairRow b hm) := by
  intro X Y he
  have hI := congrArg (fun Z => Z ∩ initialSegment a.n b.m) he
  have hO := congrArg (fun Z => Z \ initialSegment a.n b.m) he
  rw [rankPairRow_inside, rankPairRow_inside] at hI
  rw [rankPairRow_outside, rankPairRow_outside] at hO
  exact Prod.ext (map_injective _ hI) (map_injective _ hO)

theorem rankPairRow_surjective {a : Parameters} (b : Split a) (hm : b.m ≤ a.n) :
    Function.Surjective (rankPairRow b hm) := by
  intro X
  let I := initialSegment a.n b.m
  let A := X ∩ I
  let B := X \ I
  have hA : A ∈ I.powersetCard A.card := mem_powersetCard.mpr ⟨inter_subset_right,rfl⟩
  have hB : B ∈ Iᶜ.powersetCard B.card :=
    mem_powersetCard.mpr ⟨fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2,rfl⟩
  rw [← map_rankPairInside b hm] at hA
  rw [← map_rankPairOutside b hm] at hB
  obtain ⟨U,_,hU⟩ := mem_map.mp hA
  obtain ⟨V,_,hV⟩ := mem_map.mp hB
  refine ⟨(U,V), ?_⟩
  change U.map (rankPairInside b hm) ∪ V.map (rankPairOutside b hm) = X
  change U.map (rankPairInside b hm) = A at hU
  change V.map (rankPairOutside b hm) = B at hV
  rw [hU,hV,union_comm,sdiff_union_inter]

/-- Relabeling both slices into their actual ground sets preserves
containment and therefore the event of avoiding a target. -/
theorem rankPairRow_subset_iff {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (X Y : RowPair b.m b.N) :
    rankPairRow b hm X ⊆ rankPairRow b hm Y ↔ X.1 ⊆ Y.1 ∧ X.2 ⊆ Y.2 := by
  constructor
  · intro h
    have ha : rankPairRow b hm X ∩ initialSegment a.n b.m ⊆
        rankPairRow b hm Y ∩ initialSegment a.n b.m := by
      intro z hz
      exact mem_inter.mpr ⟨h (mem_inter.mp hz).1,(mem_inter.mp hz).2⟩
    have hb : rankPairRow b hm X \ initialSegment a.n b.m ⊆
        rankPairRow b hm Y \ initialSegment a.n b.m := by
      intro z hz
      exact mem_sdiff.mpr ⟨h (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩
    rw [rankPairRow_inside, rankPairRow_inside] at ha
    rw [rankPairRow_outside, rankPairRow_outside] at hb
    exact ⟨map_subset_map.mp ha,map_subset_map.mp hb⟩
  · rintro ⟨hI,hO⟩
    exact union_subset_union (map_subset_map.mpr hI) (map_subset_map.mpr hO)

theorem rankPairRow_disjoint_iff {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (X Y : RowPair b.m b.N) :
    Disjoint (rankPairRow b hm X) (rankPairRow b hm Y) ↔ PartDisjoint X Y := by
  have hc₁ : X.1.map (rankPairInside b hm) ⊆ initialSegment a.n b.m := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact orderEmbOfFin_mem _ _ _
  have hc₂ : Y.1.map (rankPairInside b hm) ⊆ initialSegment a.n b.m := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact orderEmbOfFin_mem _ _ _
  have hc₃ : X.2.map (rankPairOutside b hm) ⊆ (initialSegment a.n b.m)ᶜ := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact orderEmbOfFin_mem _ _ _
  have hc₄ : Y.2.map (rankPairOutside b hm) ⊆ (initialSegment a.n b.m)ᶜ := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact orderEmbOfFin_mem _ _ _
  simp only [rankPairRow, PartDisjoint, disjoint_union_left, disjoint_union_right, disjoint_map,
    disjoint_compl_right.mono hc₁ hc₄, disjoint_compl_left.mono hc₃ hc₂, and_true, true_and]

end WindowRanks
