module

public import Joined.Location.EndAdmissibility
public import Joined.Location.EndSlope
public import Joined.Location.PrecisionPlacement
public import Joined.Location.RestrictedInsertion

@[expose] public section

namespace Window.Location

open Finset

/-- Deleting first and then inserting at most h zeros does not exceed
the capped displacement, regardless of the two position laws. -/
theorem compress_then_insert_dominated {L l d h : ℕ} (hL : l ≤ L) (hh : L-l ≤ h)
    (hd : d ≤ L) (X I J : Row L) (hX : X.card = d) (hI : I.card = l) (hJ : J.card = l)
    (hXI : X ⊆ I) (f : Test L) (hf : ShiftedTest (d := d) f) :
    f ((compression I hI X).map (J.orderEmbOfFin hJ).toEmbedding) ≤
      f (cappedPlacementRow hd h X hX) := by
  let U := compression I hI X
  let x := X.orderEmbOfFin hX
  let u := U.orderEmbOfFin (compression_card I X hI hX hXI)
  let i := I.orderEmbOfFin hI
  let j := J.orderEmbOfFin hJ
  have hI' : univ.image (fun k => i (u k)) = X := by
    rw [← map_compression I hI X hXI]
    change univ.image (fun k => i (u k)) = U.map i.toEmbedding
    rw [← image_orderEmbOfFin_univ U (compression_card I X hI hX hXI),map_eq_image,image_image]
    rfl
  have hX' : (fun k => i (u k)) = x := by
    apply orderEmbOfFin_unique hX _ (i.strictMono.comp u.strictMono)
    intro k
    rw [← hI']
    exact mem_image.mpr ⟨k,mem_univ _,rfl⟩
  have hJ' : univ.image (fun k => j (u k)) = U.map j.toEmbedding := by
    rw [← image_orderEmbOfFin_univ U (compression_card I X hI hX hXI),map_eq_image,image_image]
    rfl
  change f (U.map j.toEmbedding) ≤ _
  rw [← hJ']
  refine capped_end_test_dominates hd h x x.strictMono (fun k => j (u k))
    (j.strictMono.comp u.strictMono) (fun k => ?_) f hf
  have h₁ := ordered_embedding_shift_le j hL (u k)
  have h₂ := embedding_position_le i (u k)
  rw [congrFun hX' k] at h₂
  omega

/-- The concrete left-end operation is uniform deletion followed by
inserting zeros in the prescribed end interval. -/
noncomputable def leftEndTest {L : ℕ} (A : Row L) (l d : ℕ) (f : Test L) : Test L :=
  deletionTest d (restrictedInsertion (l := l) A f)

theorem left_end_test_dominated {L l d h : ℕ} (A : Row L) (hl : l ≤ L) (hd : d ≤ l)
    (hh : L-l ≤ h) (hA : L-l ≤ A.card) (X : Row L) (hX : X.card = d)
    (f : Test L) (hf : ShiftedTest (d := d) f) :
    leftEndTest A l d f X ≤ f (cappedPlacementRow (hd.trans hl) h X hX) := by
  let C := (slice L l).filter (fun J => Jᶜ ⊆ A)
  let B := (slice L l).filter fun I => X ⊆ I
  let G := f (cappedPlacementRow (hd.trans hl) h X hX)
  have hB : (B.card:ℝ) = (L-d).choose (l-d) := by
    unfold B slice
    rw [card_filter_powersetCard_subset _ _ _ (subset_univ X) (hX ▸ hd),card_univ,Fintype.card_fin,hX]
  have hC : C.card = A.card.choose (L-l) := restricted_insert_positions_card A hl
  have hBp : (0:ℝ) < (L-d).choose (l-d) := by exact_mod_cast Nat.choose_pos (by omega : l-d ≤ L-d)
  have hCp : (0:ℝ) < C.card := by rw [hC]; exact_mod_cast Nat.choose_pos hA
  unfold leftEndTest deletionTest
  change (∑ I ∈ B, _) / ((L-d).choose (l-d):ℝ) ≤ G
  apply (div_le_iff₀ hBp).2
  rw [← hB,mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro I hIB
  have hI := mem_slice.mp (mem_filter.mp hIB).1
  have hXI := (mem_filter.mp hIB).2
  rw [dite_eq_left hI]
  unfold restrictedInsertion
  change (∑ J ∈ C.attach, _) / (C.card:ℝ) ≤ G
  apply (div_le_iff₀ hCp).2
  rw [← (show C.attach.card = C.card from card_attach),mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro J _
  exact compress_then_insert_dominated hl hh (hd.trans hl) X I J.val hX hI
    (mem_slice.mp (mem_filter.mp J.property).1) hXI f hf

theorem left_end_test_mean {L l d : ℕ} (A : Row L) (hl : l ≤ L) (hd : d ≤ l) (f : Test L) :
    expectation (slice L d) (leftEndTest A l d f) =
      (∑ X ∈ slice L d, ((A \ X).card.choose (L-l):ℝ)*f X) /
        ((A.card.choose (L-l):ℝ)*(l.choose d:ℝ)) := by
  rw [leftEndTest,deletion_test_mean hd hl,restricted_insertion_mean A hl]

private theorem left_end_likelihood_zero_count (L B d i k : ℕ)
    (hiB : i ≤ B) (hkB : k ≤ B) (hd : d ≤ L-i) :
    _root_.Location.leftEndLikelihood L B d i k =
      (((B-k).choose i:ℝ)*(L.choose d:ℝ))/((B.choose i:ℝ)*((L-i).choose d:ℝ)) := by
  have hk : (0:ℝ) < B.choose k := by exact_mod_cast Nat.choose_pos hkB
  have hi : (0:ℝ) < B.choose i := by exact_mod_cast Nat.choose_pos hiB
  have hh : (0:ℝ) < (L-i).choose d := by exact_mod_cast Nat.choose_pos hd
  have he := congrArg (fun n : ℕ => (n:ℝ)) (_root_.Location.end_choose_zeros B k i)
  push_cast at he
  unfold _root_.Location.leftEndLikelihood
  field_simp
  linear_combination -(L.choose d:ℝ)*he

/-- The realized mean is exactly reweighting by the original left-end
likelihood, including the ranks where the reweighting vanishes. -/
theorem left_end_test_reweighted_mean {L d i : ℕ} (A : Row L)
    (hi : i ≤ L) (hiA : i ≤ A.card) (hd : d ≤ L-i) (f : Test L) :
    expectation (slice L d) (leftEndTest A (L-i) d f) =
      expectation (slice L d) (fun X =>
        _root_.Location.leftEndLikelihood L A.card d i (X ∩ A).card * f X) := by
  rw [left_end_test_mean A (Nat.sub_le _ _) hd, Nat.sub_sub_self hi]
  have hs : (slice L d).card = L.choose d := by
    rw [slice,card_powersetCard,card_univ,Fintype.card_fin]
  unfold expectation
  rw [hs]
  have hC : (0:ℝ) < L.choose d := by exact_mod_cast Nat.choose_pos (hd.trans (Nat.sub_le _ _))
  have hCI : (0:ℝ) < A.card.choose i := by exact_mod_cast Nat.choose_pos hiA
  have hCD : (0:ℝ) < (L-i).choose d := by exact_mod_cast Nat.choose_pos hd
  rw [sum_div,sum_div]
  apply sum_congr rfl
  intro X _
  have he : A.card - (X ∩ A).card = (A \ X).card := by
    have hh := card_sdiff_add_card_inter A X
    rw [inter_comm] at hh
    omega
  rw [left_end_likelihood_zero_count L A.card d i (X ∩ A).card hiA
    (card_le_card inter_subset_right) hd,he]
  field_simp

/-- Exact finite left-end gain over the original mean. -/
theorem left_end_covariance_gain {L d i h : ℕ} (A : Row L)
    (hi : i ≤ L) (hiA : i ≤ A.card) (hd : d ≤ L-i) (hh : i ≤ h)
    (f : Test L) (hf : ShiftedTest (d := d) f) :
    let W (X : Row L) := _root_.Location.leftEndLikelihood L A.card d i (X ∩ A).card
    expectation (slice L d) (fun X => W X*f X) - expectation (slice L d) f ≤
    expectation (slice L d) (fun X => if hX : X.card = d
      then f (cappedPlacementRow (hd.trans (Nat.sub_le _ _)) h X hX) else 0) -
      expectation (slice L d) f := by
  intro W
  apply sub_le_sub_right
  rw [← left_end_test_reweighted_mean A hi hiA hd f]
  unfold expectation
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro X hX
  rw [dite_eq_left (mem_slice.mp hX)]
  apply left_end_test_dominated A (Nat.sub_le _ _) hd _ _ X (mem_slice.mp hX) f hf
  · rwa [Nat.sub_sub_self hi]
  · rwa [Nat.sub_sub_self hi]

theorem left_end_likelihood_mean_one {L d i : ℕ} (A : Row L)
    (hi : i ≤ L) (hiA : i ≤ A.card) (hd : d ≤ L-i) :
    expectation (slice L d) (fun X =>
      _root_.Location.leftEndLikelihood L A.card d i (X ∩ A).card) = 1 := by
  have h := left_end_test_reweighted_mean A hi hiA hd (fun _ => (1:ℝ))
  simp only [mul_one] at h
  rw [← h,leftEndTest,deletion_test_mean hd (Nat.sub_le _ _)]
  have hOne : restrictedInsertion (l := L-i) A (fun _ => (1:ℝ)) = fun _ => 1 := by
    ext X
    simp only [restrictedInsertion,sum_const,nsmul_eq_mul,mul_one,card_attach]
    apply div_self
    rw [restricted_insert_positions_card A (Nat.sub_le _ _),Nat.sub_sub_self hi]
    exact_mod_cast (Nat.choose_pos hiA).ne'
  rw [hOne]
  unfold expectation
  rw [sum_const,nsmul_eq_mul,mul_one,div_self]
  have hNe : (slice (L-i) d).card ≠ 0 := by
    rw [slice,card_powersetCard,card_univ,Fintype.card_fin]
    exact (Nat.choose_pos hd).ne'
  exact_mod_cast hNe


end Window.Location
