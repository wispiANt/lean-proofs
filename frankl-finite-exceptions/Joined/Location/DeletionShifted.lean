module

public import Joined.Location.CompressionOrder
public import Joined.Location.ExpansionOrder

@[expose] public section

namespace Window.Location

open Finset

/-- The retained labels after deleting a specified set of zero ordinals. -/
def retainByZeroOrdinals {L d : ℕ} (X : Row L) (hX : X.card = d) (J : Row (L-d)) : Row L :=
  (J.map ((Xᶜ).orderEmbOfFin (by rw [card_compl,Fintype.card_fin,hX])).toEmbedding)ᶜ

theorem retain_card {L n d : ℕ} (X : Row L) (hX : X.card = d) (J : Row (L-d))
    (hJ : J.card = L-n) (hn : n ≤ L) :
    (retainByZeroOrdinals X hX J).card = n := by
  unfold retainByZeroOrdinals
  rw [card_compl,card_map,Fintype.card_fin,hJ]
  omega

theorem subset_retain {L d : ℕ} (X : Row L) (hX : X.card = d) (J : Row (L-d)) :
    X ⊆ retainByZeroOrdinals X hX J := by
  intro x hx
  apply mem_compl.mpr
  intro hh
  obtain ⟨j,_,rfl⟩ := mem_map.mp hh
  exact (mem_compl.mp (orderEmbOfFin_mem _ _ _)) hx

/-- The deletion kernel can be sampled using a uniform set of zero
ordinals, independently of the word. -/
theorem deletion_test_zero_ordinals {L n d : ℕ} (hn : n ≤ L)
    (X : Row L) (hX : X.card = d) (f : Test n) :
    deletionTest d f X =
      (∑ J ∈ (slice (L-d) (L-n)).attach,
        f (compression (retainByZeroOrdinals X hX J.val)
          (retain_card X hX J.val (mem_slice.mp J.property) hn) X))/((L-d).choose (n-d):ℝ) := by
  unfold deletionTest
  congr 1
  symm
  apply sum_bij (fun J _ => retainByZeroOrdinals X hX J.val)
  · intro J _
    exact mem_filter.mpr ⟨mem_slice.mpr (retain_card X hX J.val (mem_slice.mp J.property) hn),
      subset_retain X hX J.val⟩
  · intro J _ J' _ h
    apply Subtype.ext
    unfold retainByZeroOrdinals at h
    exact map_injective _ (compl_injective h)
  · intro I hI
    obtain ⟨hIn,hXI⟩ := mem_filter.mp hI
    have hI' : Iᶜ.card = L-n := by rw [card_compl,Fintype.card_fin,mem_slice.mp hIn]
    have hZ : Xᶜ.card = L-d := by rw [card_compl,Fintype.card_fin,hX]
    have hIZ : Iᶜ ⊆ Xᶜ := compl_subset_compl.mpr hXI
    let J := compression Xᶜ hZ Iᶜ
    have hJ : J ∈ slice (L-d) (L-n) := mem_slice.mpr (compression_card _ _ _ hI' hIZ)
    refine ⟨⟨J,hJ⟩,mem_attach _ _,?_⟩
    unfold retainByZeroOrdinals
    exact congrArg compl (map_compression Xᶜ hZ Iᶜ hIZ) |>.trans (compl_compl I)
  · intro J _
    rw [dite_eq_left (retain_card X hX J.val (mem_slice.mp J.property) hn)]

theorem deletion_test_order {L n d : ℕ} (hn : n ≤ L)
    (X Y : Row L) (hX : X.card = d) (hY : Y.card = d)
    (hXY : ∀ i, X.orderEmbOfFin hX i ≤ Y.orderEmbOfFin hY i) (f : Test n)
    (hf : ShiftedTest (d := d) f) : deletionTest d f X ≤ deletionTest d f Y := by
  rw [deletion_test_zero_ordinals hn X hX f,deletion_test_zero_ordinals hn Y hY f]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro J _
  obtain ⟨hXU,hYV,hO⟩ := compression_order_same_zero_set X Y hX hY hXY J.val
    (mem_slice.mp J.property) hn
  let U := retainByZeroOrdinals X hX J.val
  let V := retainByZeroOrdinals Y hY J.val
  let a := (compression U (retain_card X hX J.val (mem_slice.mp J.property) hn) X).orderEmbOfFin
    (compression_card _ _ _ hX hXU)
  let b := (compression V (retain_card Y hY J.val (mem_slice.mp J.property) hn) Y).orderEmbOfFin
    (compression_card _ _ _ hY hYV)
  have h := shifted_test_monotone_ordered f hf a b a.strictMono b.strictMono hO
  simpa only [a,b,image_orderEmbOfFin_univ] using h

theorem deletion_test_shifted {L n d : ℕ} (hd : d ≤ n) (hn : n ≤ L) (f : Test n)
    (hf : ShiftedTest (d := d) f) :
    ShiftedTest (d := d) (deletionTest (L := L) d f) := by
  constructor
  · intro X hX
    have hX' := mem_slice.mp hX
    let Q := (slice (L-d) (L-n)).attach
    have hQ : Q.card = (L-d).choose (n-d) := by
      unfold Q
      rw [card_attach,slice,card_powersetCard,card_univ,Fintype.card_fin,← Nat.choose_symm
        (by omega : n-d ≤ L-d)]
      congr 1
      omega
    have hp : (0:ℝ) < Q.card := by
      rw [hQ]
      exact_mod_cast Nat.choose_pos (by omega : n-d ≤ L-d)
    rw [deletion_test_zero_ordinals hn X hX' f,← hQ]
    have hh (J : ↥(slice (L-d) (L-n))) :
        f (compression (retainByZeroOrdinals X hX' J.val)
          (retain_card X hX' J.val (mem_slice.mp J.property) hn) X) ∈ Set.Icc 0 1 :=
      hf.1 _ (mem_slice.mpr (compression_card _ _ _ hX' (subset_retain X hX' J.val)))
    exact ⟨div_nonneg (sum_nonneg fun j _ => (hh j).1) hp.le,
      (div_le_one hp).mpr ((sum_le_sum (fun j (_ : j ∈ Q) => (hh j).2)).trans_eq (by simp))⟩
  · intro X hX x hx y hy hxy
    have hXd := mem_slice.mp hX
    have hYd := (card_rightShift hx hy).trans hXd
    exact deletion_test_order hn X _ hXd hYd
      (order_of_prefix_count_le X _ hXd hYd (fun _ => prefixCount_rightShift_le hx hy hxy)) f hf

end Window.Location
