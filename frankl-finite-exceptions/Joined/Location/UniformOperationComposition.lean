module

public import Joined.Location.EmbeddingTransfer
public import Joined.Location.NestedRanks

@[expose] public section

namespace Window.Location

open Finset LastTools

set_option maxHeartbeats 500000 in
/-- Composing two uniform insertions amounts to drawing one uniform
retained-label mask of the final size. -/
theorem insertion_test_composition {l m L : ℕ} (hlm : l ≤ m) (hmL : m ≤ L) (f : Test L) :
    insertionTest (n := l) (insertionTest (n := m) f) = insertionTest (n := l) f := by
  funext X
  let F (A : Row L) := if hA : A.card = l then f (X.map (A.orderEmbOfFin hA).toEmbedding) else 0
  have hLeft : insertionTest (n := l) (insertionTest (n := m) f) X =
      smean (univ : Row L) m (fun A => smean A l F) := by
    have hA (A : ↥(slice L m)) :
        (∑ B ∈ (slice m l).attach, f ((X.map (B.val.orderEmbOfFin (mem_slice.mp B.property)).toEmbedding).map
          (A.val.orderEmbOfFin (mem_slice.mp A.property)).toEmbedding)) =
          ∑ C ∈ A.val.powersetCard l, F C := by
      let e := A.val.orderEmbOfFin (mem_slice.mp A.property)
      have he : A.val.powersetCard l =
          (slice m l).map (Finset.mapEmbedding e.toEmbedding).toEmbedding := by
        conv_lhs => rw [← map_orderEmbOfFin_univ A.val (mem_slice.mp A.property)]
        rw [Finset.powersetCard_map]
        rfl
      rw [he,sum_map]
      conv_rhs => rw [← sum_attach]
      apply sum_congr rfl
      intro B _
      let b := B.val.orderEmbOfFin (mem_slice.mp B.property)
      let C := B.val.map e.toEmbedding
      have hC : C.card = l := (card_map _).trans (mem_slice.mp B.property)
      have hEmb : C.orderEmbOfFin hC = b.trans e := by
        symm
        apply orderEmbOfFin_unique'
        intro j
        exact mem_map.mpr ⟨b j,orderEmbOfFin_mem ..,rfl⟩
      change f ((X.map b.toEmbedding).map e.toEmbedding) = F C
      rw [show F C = f (X.map (C.orderEmbOfFin hC).toEmbedding) by simp [F,hC],hEmb,map_map]
      rfl
    unfold insertionTest
    simp only [← sum_div,div_div]
    rw [sum_comm]
    simp_rw [hA]
    rw [smean_eq]
    simp only [card_univ,Fintype.card_fin]
    calc
      _ = (∑ A ∈ (slice L m).attach, (∑ C ∈ A.val.powersetCard l, F C)/(m.choose l:ℝ))/
          (L.choose m:ℝ) := by rw [← sum_div,div_div,mul_comm (m.choose l:ℝ)]
      _ = _ := by
        congr 1
        conv_rhs =>
          change ∑ A ∈ slice L m, smean A l F
          rw [← sum_attach]
        apply sum_congr rfl
        intro A _
        rw [smean_eq,mem_slice.mp A.property]
  rw [hLeft,_root_.Location.nested_slice_small_mean (univ : Row L) l m hlm (by simpa using hmL)]
  unfold insertionTest
  rw [smean_eq]
  simp only [card_univ,Fintype.card_fin]
  congr 1
  conv_lhs =>
    change ∑ A ∈ slice L l,F A
    rw [← sum_attach]
  exact sum_congr rfl (fun A _ => by simp [F,mem_slice.mp A.property])

/-- The adjoint uniform deletion operators compose on the sampled slice. -/
theorem deletion_test_composition {l m L d : ℕ} (hd : d ≤ l) (hlm : l ≤ m) (hmL : m ≤ L)
    (f : Test l) (Y : Row L) (hY : Y ∈ slice L d) :
    deletionTest d (deletionTest (n := l) d f : Test m) Y = deletionTest d f Y := by
  let g (X : Row L) : ℝ := if X = Y then 1 else 0
  have hLeft : expectation (slice L d) (fun X => deletionTest d
      (deletionTest (n := l) d f : Test m) X*g X) =
      expectation (slice L d) (fun X => deletionTest d f X*g X) := by
    rw [← mean_insert_delete_adjoint (hd.trans hlm) hmL,
      ← mean_insert_delete_adjoint hd hlm,
      insertion_test_composition hlm hmL,
      mean_insert_delete_adjoint hd (hlm.trans hmL)]
  unfold expectation at hLeft
  have hCard : (0:ℝ) < (slice L d).card := by
    rw [slice,card_powersetCard,card_univ,Fintype.card_fin]
    exact_mod_cast Nat.choose_pos (hd.trans (hlm.trans hmL))
  have hh := (div_left_inj₀ hCard.ne').mp hLeft
  simp only [g,mul_ite,mul_one,mul_zero,sum_ite_eq',hY,ite_true] at hh
  exact hh

end Window.Location
