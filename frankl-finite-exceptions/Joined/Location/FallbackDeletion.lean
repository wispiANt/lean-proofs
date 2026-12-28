module

public import Joined.Location.DeletionShifted

@[expose] public section

namespace Window.Location

open Finset

theorem rightmost_ordinals_card {a t : ℕ} (ht : t ≤ a) :
    ((univ : Row a).filter (fun i => a-t ≤ i.val)).card = t := by
  have he : (univ : Row a).filter (fun i => a-t ≤ i.val) = (initialSegment a (a-t))ᶜ := by
    ext i
    simp [mem_initialSegment]
  rw [he,card_compl,Fintype.card_fin,card_initialSegment (Nat.sub_le _ _),Nat.sub_sub_self ht]

/-- Keeping the earlier zeros and deleting the last L-n zeros puts
every remaining one as far to the right as any deletion of L-n zeros. -/
theorem rightmost_zero_deletion_dominates {L n d : ℕ} (hd : d ≤ n) (hn : n ≤ L)
    (X : Row L) (hX : X.card = d) (I : Row L) (hI : I.card = n) (hXI : X ⊆ I)
    (f : Test n) (hf : ShiftedTest (d := d) f) :
    let J : Row (L-d) := univ.filter fun i => (n-d) ≤ i.val
    let U := retainByZeroOrdinals X hX J
    let hU : U.card = n := by
      unfold U retainByZeroOrdinals
      rw [card_compl,card_map,Fintype.card_fin]
      have he : n-d = (L-d)-(L-n) := by omega
      rw [show J.card = L-n by
        dsimp [J]
        rw [he]
        exact rightmost_ordinals_card (by omega)]
      omega
    f (compression I hI X) ≤ f (compression U hU X) := by
  intro J U hU
  let Z := (Xᶜ).orderEmbOfFin (by rw [card_compl,Fintype.card_fin,hX])
  have hXU : X ⊆ U := by
    intro x hx
    apply mem_compl.mpr
    intro hh
    obtain ⟨j,_,rfl⟩ := mem_map.mp hh
    exact (mem_compl.mp (orderEmbOfFin_mem _ _ _)) hx
  let x := X.orderEmbOfFin hX
  let i := (compression I hI X).orderEmbOfFin (compression_card I X hI hX hXI)
  let j := (compression U hU X).orderEmbOfFin (compression_card U X hU hX hXU)
  have hOrder (k : Fin d) : i k ≤ j k := by
    change (i k).val ≤ (j k).val
    unfold i j
    rw [compression_position I X hI hX hXI,compression_position U X hU hX hXU]
    let b := (x k).val
    have hP : prefixCount b U = min b ((n-d)+k.val) := by
      have hXb : prefixCount b X = k.val := count_before_order_index X hX k
      have hXcb := complement_prefix_count X (x k).isLt.le
      change prefixCount b X + prefixCount b Xᶜ = b at hXcb
      have hUb := complement_prefix_count U (x k).isLt.le
      change prefixCount b U + prefixCount b Uᶜ = b at hUb
      have hComp : Uᶜ = J.map Z.toEmbedding := by simp [U,retainByZeroOrdinals,Z]
      rw [hComp] at hUb
      have hCount : prefixCount b (J.map Z.toEmbedding) =
          ((univ : Row (L-d)).filter (fun j => n-d ≤ j.val ∧ j.val < b-k.val)).card := by
        unfold prefixCount
        have he : (J.map Z.toEmbedding ∩ initialSegment L b) =
            ((univ : Row (L-d)).filter (fun j => n-d ≤ j.val ∧ j.val < b-k.val)).map Z.toEmbedding := by
          ext z
          simp only [mem_inter,mem_initialSegment,mem_map,mem_filter,mem_univ,true_and,J]
          constructor
          · rintro ⟨⟨j,hj,rfl⟩,hz⟩
            have hjb := (zero_before_one_iff X hX k j).mp hz
            exact ⟨j,⟨hj,by dsimp [b,x]; omega⟩,rfl⟩
          · rintro ⟨j,⟨hj,hjb⟩,rfl⟩
            exact ⟨⟨j,hj,rfl⟩,(zero_before_one_iff X hX k j).mpr (by dsimp [b,x] at *; omega)⟩
        rw [he,card_map]
      have hB : b-k.val ≤ L-d := by
        have hbz : prefixCount b Xᶜ ≤ Xᶜ.card := card_le_card inter_subset_left
        rw [card_compl,Fintype.card_fin,hX] at hbz
        omega
      have hC : ((univ : Row (L-d)).filter
          (fun j => n-d ≤ j.val ∧ j.val < b-k.val)).card = (b-k.val)-(n-d) := by
        have he : ((univ : Row (L-d)).filter (fun j => n-d ≤ j.val ∧ j.val < b-k.val)) =
            initialSegment (L-d) (b-k.val) \ initialSegment (L-d) (n-d) := by
          ext z
          simp [mem_initialSegment,and_comm]
        rw [he]
        by_cases hlt : n-d ≤ b-k.val
        · rw [card_sdiff_of_subset (fun y hy => mem_initialSegment.mpr
            ((mem_initialSegment.mp hy).trans_le hlt)),card_initialSegment hB,
            card_initialSegment (by omega : n-d ≤ L-d)]
        · rw [sdiff_eq_empty_iff_subset.mpr (fun y hy => mem_initialSegment.mpr
            ((mem_initialSegment.mp hy).trans_le (by omega : b-k.val ≤ n-d))),card_empty]
          omega
      rw [hCount,hC] at hUb
      omega
    rw [hP]
    apply le_min
    · have h := card_le_card (inter_subset_right : I ∩ initialSegment L b ⊆ initialSegment L b)
      rwa [card_initialSegment (x k).isLt.le] at h
    · unfold prefixCount
      have hh : I ∩ initialSegment L b ⊆ X ∩ initialSegment L b ∪ (I \ X) := by
        intro z hz
        by_cases h : z ∈ X
        · exact mem_union_left _ (mem_inter.mpr ⟨h,(mem_inter.mp hz).2⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hz).1,h⟩)
      have h₁ := (card_le_card hh).trans (card_union_le _ _)
      rw [card_sdiff_of_subset hXI,hI,hX,show (X ∩ initialSegment L b).card = k.val
        from count_before_order_index X hX k] at h₁
      change (I ∩ initialSegment L b).card ≤ k.val+(n-d) at h₁
      change (I ∩ initialSegment L b).card ≤ n-d+k.val
      omega
  have hh := shifted_test_monotone_ordered f hf i j i.strictMono j.strictMono hOrder
  simpa only [i,j,image_orderEmbOfFin_univ] using hh

end Window.Location
