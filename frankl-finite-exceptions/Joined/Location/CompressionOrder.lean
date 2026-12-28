module

public import Joined.Location.Deletion
public import Joined.Location.DeletionRankOrder

@[expose] public section

namespace Window.Location

open Finset

theorem compression_card {L n d : ℕ} (I X : Row L) (hI : I.card = n) (hX : X.card = d)
    (hXI : X ⊆ I) : (compression I hI X).card = d := by
  rw [← card_map (I.orderEmbOfFin hI).toEmbedding,map_compression I hI X hXI,hX]

theorem compression_position {L n d : ℕ} (I X : Row L) (hI : I.card = n) (hX : X.card = d)
    (hXI : X ⊆ I) (i : Fin d) :
    ((compression I hI X).orderEmbOfFin (compression_card I X hI hX hXI) i).val =
      prefixCount (X.orderEmbOfFin hX i).val I := by
  let R := I.orderEmbOfFin hI
  let C := (compression I hI X).orderEmbOfFin (compression_card I X hI hX hXI)
  have hEq : (fun j => R (C j)) = X.orderEmbOfFin hX := by
    apply orderEmbOfFin_unique hX _ (R.strictMono.comp C.strictMono)
    intro j
    rw [← map_compression I hI X hXI]
    exact mem_map.mpr ⟨C j,orderEmbOfFin_mem _ _ _,rfl⟩
  change (C i).val = _
  rw [← congrFun hEq i]
  exact (count_before_order_index I hI (C i)).symm

private theorem zeros_deleted_before {L d : ℕ} (X : Row L) (hX : X.card = d)
    (J : Row (L-d)) (i : Fin d) :
    prefixCount (X.orderEmbOfFin hX i).val
      (J.map ((Xᶜ).orderEmbOfFin (by rw [card_compl,Fintype.card_fin,hX])).toEmbedding) =
      (J.filter fun j => i.val+j.val < (X.orderEmbOfFin hX i).val).card := by
  let R := (Xᶜ).orderEmbOfFin (by rw [card_compl,Fintype.card_fin,hX])
  let x := X.orderEmbOfFin hX i
  change (J.map R.toEmbedding ∩ initialSegment L x.val).card = _
  have h : J.map R.toEmbedding ∩ initialSegment L x.val =
      (J.filter fun j => i.val+j.val < x.val).map R.toEmbedding := by
    ext z
    simp only [mem_inter,mem_initialSegment,mem_map,mem_filter]
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,hz⟩
      exact ⟨j,⟨hj,(zero_before_one_iff X hX i j).mp hz⟩,rfl⟩
    · rintro ⟨j,⟨hj,hlt⟩,rfl⟩
      exact ⟨⟨j,hj,rfl⟩,(zero_before_one_iff X hX i j).mpr hlt⟩
  rw [h,card_map]

/-- Compress two ordered words after deleting the same set of zero
ordinals. Their one coordinates stay ordered. -/
theorem compression_order_same_zero_set {L n d : ℕ} (X Y : Row L)
    (hX : X.card = d) (hY : Y.card = d)
    (hXY : ∀ i, X.orderEmbOfFin hX i ≤ Y.orderEmbOfFin hY i)
    (J : Row (L-d)) (hJ : J.card = L-n) (hn : n ≤ L) :
    let U := ((J.map ((Xᶜ).orderEmbOfFin (by rw [card_compl,Fintype.card_fin,hX])).toEmbedding)ᶜ)
    let V := ((J.map ((Yᶜ).orderEmbOfFin (by rw [card_compl,Fintype.card_fin,hY])).toEmbedding)ᶜ)
    let hU : U.card = n := by dsimp only [U]; rw [card_compl,card_map,Fintype.card_fin,hJ]; omega
    let hV : V.card = n := by dsimp only [V]; rw [card_compl,card_map,Fintype.card_fin,hJ]; omega
    ∃ hXU : X ⊆ U, ∃ hYV : Y ⊆ V,
      ∀ i, (compression U hU X).orderEmbOfFin (compression_card U X hU hX hXU) i ≤
        (compression V hV Y).orderEmbOfFin (compression_card V Y hV hY hYV) i := by
  intro U V hU hV
  have hXU : X ⊆ U := by
    intro x hx
    apply mem_compl.mpr
    intro hh
    obtain ⟨j,_,rfl⟩ := mem_map.mp hh
    exact (mem_compl.mp (orderEmbOfFin_mem _ _ _)) hx
  have hYV : Y ⊆ V := by
    intro y hy
    apply mem_compl.mpr
    intro hh
    obtain ⟨j,_,rfl⟩ := mem_map.mp hh
    exact (mem_compl.mp (orderEmbOfFin_mem _ _ _)) hy
  refine ⟨hXU,hYV,fun i => ?_⟩
  let x := X.orderEmbOfFin hX i
  let y := Y.orderEmbOfFin hY i
  change ((compression U hU X).orderEmbOfFin (compression_card U X hU hX hXU) i).val ≤
    ((compression V hV Y).orderEmbOfFin (compression_card V Y hV hY hYV) i).val
  rw [compression_position U X hU hX hXU i,compression_position V Y hV hY hYV i]
  change prefixCount x.val U ≤ prefixCount y.val V
  have hu := complement_prefix_count U x.isLt.le
  have hv := complement_prefix_count V y.isLt.le
  let A := J.filter fun j => i.val+j.val < x.val
  let B := J.filter fun j => i.val+j.val < y.val
  have ha : prefixCount x.val Uᶜ = A.card := by
    simp only [U,compl_compl]
    exact zeros_deleted_before X hX J i
  have hb : prefixCount y.val Vᶜ = B.card := by
    simp only [V,compl_compl]
    exact zeros_deleted_before Y hY J i
  have hxy : x.val ≤ y.val := hXY i
  have hsub : A ⊆ B := by
    intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.trans_le hxy⟩
  have hdiff : (B \ A).card ≤ y.val-x.val := by
    let f (j : Fin (L-d)) := i.val+j.val
    have hIn : (B \ A).image f ⊆ Ico x.val y.val := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      obtain ⟨hjB,hjA⟩ := mem_sdiff.mp hj
      have hjJ := (mem_filter.mp hjB).1
      exact mem_Ico.mpr ⟨le_of_not_gt (fun hh => hjA (mem_filter.mpr ⟨hjJ,hh⟩)),
        (mem_filter.mp hjB).2⟩
    have hc := card_le_card hIn
    rw [card_image_of_injective _ (fun a b hab => Fin.ext (Nat.add_left_cancel hab)),Nat.card_Ico] at hc
    exact hc
  rw [card_sdiff_of_subset hsub] at hdiff
  omega

end Window.Location
