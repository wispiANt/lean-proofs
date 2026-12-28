module

public import Joined.Location.Deletion
public import Joined.Location.EndPlacement

@[expose] public section

namespace Window.Location

open Finset

theorem embedding_position_le {n L : ℕ} (R : Fin n ↪o Fin L) (i : Fin n) :
    i.val ≤ (R i).val := by
  have hsub : (Iic i).image R ⊆ Iic (R i) := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact mem_Iic.mpr (R.monotone (mem_Iic.mp hj))
  have h := card_le_card hsub
  rw [card_image_of_injective _ R.injective, Fin.card_Iic, Fin.card_Iic] at h
  omega

/-- Compression after deleting zeros cannot move any ordered one to the
right. Hence the capped rightward placement dominates each outcome. -/
theorem compressed_test_le_capped {L n d h : ℕ} (hd : d ≤ n)
    (I X : Row L) (hI : I.card = n) (hX : X.card = d) (hXI : X ⊆ I)
    (f : Test n) (hf : ShiftedTest (d := d) f) :
    f (compression I hI X) ≤
      f (univ.image (capped_end_placement hd h (X.orderEmbOfFin hX))) := by
  let Y := compression I hI X
  let A := I.orderEmbOfFin hI
  have hmap : Y.map A.toEmbedding = X := map_compression I hI X hXI
  have hY : Y.card = d := by rw [← card_map A.toEmbedding, hmap, hX]
  let R := Y.orderEmbOfFin hY
  have hR : (fun i => A (R i)) = X.orderEmbOfFin hX := by
    apply orderEmbOfFin_unique hX _ (A.strictMono.comp R.strictMono)
    intro i
    rw [← hmap]
    exact mem_map.mpr ⟨R i,orderEmbOfFin_mem _ _ _,rfl⟩
  have hYim : univ.image R = Y := image_orderEmbOfFin_univ Y hY
  change f Y ≤ _
  rw [← hYim]
  refine capped_end_test_dominates hd h (X.orderEmbOfFin hX) (X.orderEmbOfFin hX).strictMono
    R R.strictMono (fun i => ?_) f hf
  have hi := embedding_position_le A (R i)
  exact (hi.trans_eq (congrArg Fin.val (congrFun hR i))).trans (Nat.le_add_right _ h)

/-- The two unaveraged tests in §19.4 satisfy the required domination
when the capped-placement test is evaluated on the input slice. -/
theorem deletion_test_le_capped {L n d h : ℕ} (hd : d ≤ n) (hn : n ≤ L)
    (X : Row L) (hX : X ∈ slice L d) (f : Test n) (hf : ShiftedTest (d := d) f) :
    deletionTest d f X ≤
      f (univ.image (capped_end_placement hd h (X.orderEmbOfFin (mem_powersetCard.mp hX).2))) := by
  let B := (slice L n).filter fun I => X ⊆ I
  let a := f (univ.image (capped_end_placement hd h (X.orderEmbOfFin (mem_powersetCard.mp hX).2)))
  have hcard : B.card = (L-d).choose (n-d) := by
    unfold B slice
    rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (by rwa [(mem_powersetCard.mp hX).2]),
      card_univ,Fintype.card_fin,(mem_powersetCard.mp hX).2]
  have hden : (0 : ℝ) < ((L-d).choose (n-d) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  unfold deletionTest
  change (∑ I ∈ B, _) / _ ≤ a
  rw [div_le_iff₀ hden, ← hcard, mul_comm, ← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro I hI
  have hc := (mem_powersetCard.mp (mem_filter.mp hI).1).2
  rw [dite_eq_left hc]
  exact compressed_test_le_capped hd I X hc (mem_powersetCard.mp hX).2 (mem_filter.mp hI).2 f hf

end Window.Location
