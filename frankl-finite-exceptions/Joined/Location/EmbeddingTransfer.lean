module

public import Joined.Location.Deletion
public import Joined.Location.HalfspaceTransfer
public import Joined.Location.MeshDisplacement

@[expose] public section

namespace Window.Location

open Finset

/-- Pull back a test by a uniform increasing embedding. -/
noncomputable def insertionTest {n L : ℕ} (f : Test L) : Test n :=
  fun X => (∑ I ∈ (slice L n).attach,
    f (X.map (I.val.orderEmbOfFin (mem_slice.mp I.property)).toEmbedding))/(L.choose n:ℝ)

theorem mean_insert_delete_adjoint {n L d : ℕ} (hd : d ≤ n) (_hn : n ≤ L)
    (f : Test n) (g : Test L) :
    expectation (slice n d) (fun X => f X*insertionTest g X) =
      expectation (slice L d) (fun Y => deletionTest d f Y*g Y) := by
  let test (I Y : Row L) := if hI : I.card = n then f (compression I hI Y)*g Y else 0
  have h := retained_labels_joint_law (univ : Row L) d n hd test
  simp only [card_univ,Fintype.card_fin] at h
  change (∑ I ∈ slice L n, ∑ Y ∈ I.powersetCard d, test I Y) / _ =
    (∑ Y ∈ slice L d, ∑ I ∈ (slice L n).filter (fun I => Y ⊆ I), test I Y) / _ at h
  have H (I : Row L) (hI : I ∈ slice L n) :
      ∑ Y ∈ I.powersetCard d, test I Y =
        ∑ X ∈ slice n d, f X*g (X.map (I.orderEmbOfFin (mem_slice.mp hI)).toEmbedding) := by
    let R := I.orderEmbOfFin (mem_slice.mp hI)
    have hw : I.powersetCard d = (slice n d).map (Finset.mapEmbedding R.toEmbedding).toEmbedding := by
      conv_lhs => rw [← map_orderEmbOfFin_univ I (mem_slice.mp hI)]
      rw [Finset.powersetCard_map]
      rfl
    rw [hw,sum_map]
    apply sum_congr rfl
    intro X _
    simp only [test, dite_eq_left (mem_slice.mp hI)]
    change f (compression I (mem_slice.mp hI) (X.map R.toEmbedding))*g (X.map R.toEmbedding) = _
    rw [compression_map]
  have h₁ : (∑ I ∈ slice L n, ∑ Y ∈ I.powersetCard d, test I Y) =
      ∑ I ∈ (slice L n).attach,
        ∑ X ∈ slice n d, f X*g (X.map (I.val.orderEmbOfFin (mem_slice.mp I.property)).toEmbedding) := by
    rw [← sum_attach]
    exact sum_congr rfl fun I _ => H I.val I.property
  have h₂ (Y : Row L) (I : Row L) :
      test I Y = (if hI : I.card = n then f (compression I hI Y) else 0)*g Y := by
    unfold test
    split <;> simp_all
  rw [h₁, sum_comm] at h
  have hCard (Q k : ℕ) : (slice Q k).card = Q.choose k := by
    rw [slice,card_powersetCard,card_univ,Fintype.card_fin]
  unfold expectation insertionTest deletionTest
  simp only [hCard, ← mul_div_assoc, div_mul_eq_mul_div, mul_sum, ← sum_div, div_div]
  simp only [h₂, ← sum_mul] at h
  simpa only [mul_comm (L.choose d:ℝ)] using h

theorem insertion_test_mean {n L d : ℕ} (hd : d ≤ n) (_hn : n ≤ L) (g : Test L) :
    expectation (slice n d) (insertionTest g) = expectation (slice L d) g := by
  have h := mean_insert_delete_adjoint hd _hn (fun _ : Row n => 1) g
  have hOne (Y : Row L) (hY : Y ∈ slice L d) : deletionTest d (fun _ : Row n => 1) Y = 1 := by
    unfold deletionTest
    have hy := mem_slice.mp hY
    have hCard : ((slice L n).filter fun I => Y ⊆ I).card = (L-d).choose (n-d) := by
      rw [slice, card_filter_powersetCard_subset Y univ n (subset_univ Y) (hy ▸ hd), card_univ, Fintype.card_fin,hy]
    rw [sum_congr rfl (fun I hI => dite_eq_left (mem_slice.mp (mem_filter.mp hI).1)),sum_const,nsmul_eq_mul,
      mul_one,hCard, div_self]
    exact_mod_cast (Nat.choose_pos (by omega : n-d ≤ L-d)).ne'
  rw [show (fun X => (1:ℝ)*insertionTest g X) = insertionTest g by ext X; simp] at h
  unfold expectation at h ⊢
  rw [h]
  congr 1
  exact sum_congr rfl fun Y hY => by dsimp only; rw [hOne Y hY,one_mul]

/-- Conditional expectation in the forward direction preserves the
comparison with a coupled threshold up to its sign disagreement. -/
theorem insertion_test_l1_le {n L d : ℕ} (hd : d ≤ n) (hn : n ≤ L)
    (g V : Test L) (U : Test n) :
    expectation (slice n d) (fun X => |insertionTest g X-U X|) ≤
      expectation (slice L d) (fun Y => |g Y-V Y|) +
      expectation ((slice n d) ×ˢ (slice L n).attach)
        (fun p => |V (p.1.map (p.2.val.orderEmbOfFin (mem_slice.mp p.2.property)).toEmbedding)-U p.1|) := by
  let S := (slice L n).attach
  let A (X : Row n) (I : ↥(slice L n)) :=
    X.map (I.val.orderEmbOfFin (mem_slice.mp I.property)).toEmbedding
  have hD : (0:ℝ) < L.choose n := by exact_mod_cast Nat.choose_pos hn
  have hS : (S.card:ℝ) = L.choose n := by
    dsimp [S]
    rw [card_attach,slice,card_powersetCard,card_univ,Fintype.card_fin]
  have hstep (X : Row n) : |insertionTest g X-U X| ≤
      insertionTest (fun Y => |g Y-V Y|) X +
      (∑ I ∈ S, |V (A X I)-U X|)/(L.choose n:ℝ) := by
    unfold insertionTest
    have hEq : (∑ I ∈ S, U X) / (L.choose n:ℝ) = U X := by
      rw [sum_const,nsmul_eq_mul,hS]
      exact mul_div_cancel_left₀ _ hD.ne'
    rw [← hEq, ← sub_div, ← sum_sub_distrib,abs_div,abs_of_pos hD,hEq, ← add_div]
    apply div_le_div_of_nonneg_right _ hD.le
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro I _
    exact abs_sub_le (g (A X I)) (V (A X I)) (U X)
  unfold expectation
  have hmean := insertion_test_mean hd hn (fun Y => |g Y-V Y|)
  unfold expectation at hmean
  have hcards : (((slice n d) ×ˢ S).card : ℝ) = ((slice n d).card:ℝ)*(L.choose n:ℝ) := by
    rw [card_product,Nat.cast_mul,hS]
  change _ ≤ _ + (∑ p ∈ (slice n d) ×ˢ S, |V (A p.1 p.2)-U p.1|)/_
  rw [hcards, sum_product, ← hmean]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun X _ => hstep X) (by positivity)).trans_eq ?_
  rw [sum_add_distrib,add_div, ← sum_div, div_div, mul_comm (L.choose n:ℝ)]

end Window.Location
