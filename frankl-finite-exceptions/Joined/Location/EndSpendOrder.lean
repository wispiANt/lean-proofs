module

public import Joined.Location.LeftEndGain
public import Joined.Location.RightEndTest
public import Joined.Location.UniformInsertionOrder

@[expose] public section

namespace Window.Location

open Finset

/-- Restricting the set of admissible increasing embeddings still
preserves shifted tests on the contracted mesh. -/
theorem restricted_insertion_shifted {L l d : ℕ} (A : Row L) (hl : l ≤ L)
    (hA : L-l ≤ A.card) (f : Test L) (hf : ShiftedTest (d := d) f) :
    ShiftedTest (d := d) (restrictedInsertion (l := l) A f) := by
  let C := (slice L l).filter fun I => Iᶜ ⊆ A
  let R (I : ↥C) := I.val.orderEmbOfFin (mem_slice.mp (mem_filter.mp I.property).1)
  have hC : (0:ℝ) < C.card := by
    rw [restricted_insert_positions_card A hl]
    exact_mod_cast Nat.choose_pos hA
  constructor
  · intro X hX
    change (∑ I ∈ C.attach, f (X.map (R I).toEmbedding))/(C.card:ℝ) ∈ Set.Icc 0 1
    have hRange (I : ↥C) : f (X.map (R I).toEmbedding) ∈ Set.Icc 0 1 :=
      hf.1 _ (mem_slice.mpr ((card_map _).trans (mem_slice.mp hX)))
    refine ⟨div_nonneg (sum_nonneg fun I _ => (hRange I).1) hC.le,(div_le_iff₀ hC).2 ?_⟩
    rw [one_mul]
    exact (sum_le_sum fun I _ => (hRange I).2).trans_eq (by simp)
  · intro X hX x hx y hy hxy
    change (∑ I ∈ C.attach, f (X.map (R I).toEmbedding))/(C.card:ℝ) ≤
      (∑ I ∈ C.attach, f ((rightShift X x y).map (R I).toEmbedding))/(C.card:ℝ)
    apply div_le_div_of_nonneg_right _ hC.le
    apply sum_le_sum
    intro I _
    let e := R I
    have hMem : e y ∉ X.map e.toEmbedding := by
      intro h
      obtain ⟨z,hz,he⟩ := mem_map.mp h
      exact hy (e.injective he ▸ hz)
    have hf' := hf.2 (X.map e.toEmbedding) (mem_slice.mpr ((card_map _).trans (mem_slice.mp hX))) (e x)
      (mem_map.mpr ⟨x,hx,rfl⟩) (e y) hMem (e.strictMono hxy)
    change f (X.map e.toEmbedding) ≤ f ((rightShift X x y).map e.toEmbedding)
    unfold rightShift at hf' ⊢
    rw [map_insert,map_erase]
    exact hf'

theorem left_end_test_shifted {L l d : ℕ} (A : Row L) (hl : l ≤ L)
    (hd : d ≤ l) (hA : L-l ≤ A.card) (f : Test L) (hf : ShiftedTest (d := d) f) :
    ShiftedTest (d := d) (leftEndTest A l d f) :=
  deletion_test_shifted hd hl _ (restricted_insertion_shifted A hl hA f hf)

/-- Tracing the same retained zero ordinals through two ordered
rows preserves the shifted comparison. -/
theorem rightmost_deletion_shifted {L n d : ℕ} (hd : d ≤ n) (hn : n ≤ L)
    (f : Test n) (hf : ShiftedTest (d := d) f) :
    ShiftedTest (d := d) (rightmostDeletion hd hn f) := by
  let J : Row (L-d) := univ.filter fun x => n-d ≤ x.val
  have hJ : J.card = L-n := by
    unfold J
    rw [show n-d = (L-d)-(L-n) by omega]
    exact rightmost_ordinals_card (by omega)
  have hEval (X : Row L) (hX : X.card = d) :
      rightmostDeletion hd hn f X =
        f (compression (retainByZeroOrdinals X hX J) (retain_card X hX J hJ hn) X) := by
    rw [rightmostDeletion,dite_eq_left hX]
  constructor
  · intro X hX
    have hX' := mem_slice.mp hX
    rw [hEval X hX']
    exact hf.1 _ (mem_slice.mpr (compression_card _ _ _ hX' (subset_retain X hX' J)))
  · intro X hX x hx y hy hxy
    let Y := rightShift X x y
    have hXd := mem_slice.mp hX
    have hYd : Y.card = d := (card_rightShift hx hy).trans hXd
    have hXY := order_of_prefix_count_le X Y hXd hYd (fun _ => prefixCount_rightShift_le hx hy hxy)
    obtain ⟨hXU,hYV,hO⟩ := compression_order_same_zero_set X Y hXd hYd hXY J hJ hn
    let U := retainByZeroOrdinals X hXd J
    let V := retainByZeroOrdinals Y hYd J
    let a := (compression U (retain_card X hXd J hJ hn) X).orderEmbOfFin
      (compression_card _ _ _ hXd hXU)
    let b := (compression V (retain_card Y hYd J hJ hn) Y).orderEmbOfFin
      (compression_card _ _ _ hYd hYV)
    have h := shifted_test_monotone_ordered f hf a b a.strictMono b.strictMono hO
    rw [hEval X hXd,hEval Y hYd]
    simpa only [a,b,image_orderEmbOfFin_univ] using h

theorem right_end_test_shifted {L d : ℕ} (hd : d ≤ L) (i : ℕ)
    (f : Test L) (hf : ShiftedTest (d := d) f) :
    ShiftedTest (d := d) (rightEndTest i d hd f) :=
  insertion_test_shifted (Nat.le_add_right L i) _ (rightmost_deletion_shifted hd _ f hf)

end Window.Location

namespace Window.Location

open Finset

/-- For a fixed row the test obtained by varying the retained labels
of an increasing embedding is itself shifted. -/
theorem shifted_test_on_retained_sets {L l d : ℕ} (X : Row l) (hX : X.card = d)
    (f : Test L) (hf : ShiftedTest (d := d) f) :
    ShiftedTest (d := l) (fun I : Row L =>
      if h : I.card = l then f (X.map (I.orderEmbOfFin h).toEmbedding) else 0) := by
  constructor
  · intro I hI
    have h := mem_slice.mp hI
    dsimp only
    rw [dite_eq_left h]
    exact hf.1 _ (mem_slice.mpr ((card_map _).trans hX))
  · intro I hI x hx y hy hxy
    let J := rightShift I x y
    have hI' := mem_slice.mp hI
    have hJ : J.card = l := (card_rightShift hx hy).trans hI'
    let e := I.orderEmbOfFin hI'
    let e' := J.orderEmbOfFin hJ
    have hE := order_of_prefix_count_le I J hI' hJ (fun _ => prefixCount_rightShift_le hx hy hxy)
    let R := X.orderEmbOfFin hX
    have he : (univ : Row d).image (fun k => e (R k)) = X.map e.toEmbedding := by
      rw [← map_orderEmbOfFin_univ X hX,map_map]
      exact (map_eq_image (R.toEmbedding.trans e.toEmbedding) univ).symm
    have he' : (univ : Row d).image (fun k => e' (R k)) = X.map e'.toEmbedding := by
      rw [← map_orderEmbOfFin_univ X hX,map_map]
      exact (map_eq_image (R.toEmbedding.trans e'.toEmbedding) univ).symm
    have h := shifted_test_monotone_ordered f hf (fun k => e (R k)) (fun k => e' (R k))
      (e.strictMono.comp R.strictMono) (e'.strictMono.comp R.strictMono) (fun k => hE (R k))
    rw [he,he'] at h
    change (if h : I.card = l then f (X.map (I.orderEmbOfFin h).toEmbedding) else 0) ≤
      (if h : J.card = l then f (X.map (J.orderEmbOfFin h).toEmbedding) else 0)
    rw [dite_eq_left hI',dite_eq_left hJ]
    exact h

set_option maxHeartbeats 1200000 in
/-- Restricting removed labels to an initial interval is at least as
favorable to a shifted test as a full-mesh uniform insertion. -/
theorem prefix_restricted_insertion_dominates_uniform {L l d B : ℕ} (hl : l ≤ L) (hB : B ≤ L)
    (hI : L-l ≤ B) (X : Row l) (hX : X.card = d) (f : Test L) (hf : ShiftedTest (d := d) f) :
    insertionTest f X ≤ restrictedInsertion (initialSegment L B) f X := by
  let g (I : Row L) : ℝ := if h : I.card = l then f (X.map (I.orderEmbOfFin h).toEmbedding) else 0
  let j₀ := l-(L-B)
  let C := (slice L l).filter fun I => Iᶜ ⊆ initialSegment L B
  have hg : ShiftedTest (d := l) g := shifted_test_on_retained_sets X hX f hf
  have hC : C = naturalRank L l B j₀ := by
    ext I
    simp only [C,naturalRank,mem_filter]
    constructor
    · rintro ⟨hI,hSub⟩
      have hI' := mem_slice.mp hI
      have hSuffix : (initialSegment L B)ᶜ ⊆ I := by
        intro x hx
        by_contra! he
        exact (mem_compl.mp hx) (hSub (mem_compl.mpr he))
      have he : I \ initialSegment L B = (initialSegment L B)ᶜ := by
        ext x
        simp only [mem_sdiff,mem_compl]
        exact ⟨And.right,fun hx => ⟨hSuffix (mem_compl.mpr hx),hx⟩⟩
      have hP := card_sdiff_add_card_inter I (initialSegment L B)
      rw [he,card_compl,Fintype.card_fin,card_initialSegment hB,hI'] at hP
      exact ⟨hI,by unfold j₀ prefixCount; omega⟩
    · rintro ⟨hI,hRank⟩
      have hI' := mem_slice.mp hI
      have hP := card_sdiff_add_card_inter I (initialSegment L B)
      change (I ∩ initialSegment L B).card = j₀ at hRank
      rw [hRank,hI'] at hP
      have hEq : I \ initialSegment L B = (initialSegment L B)ᶜ := by
        apply eq_of_subset_of_card_le
        · exact fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2
        · rw [card_compl,Fintype.card_fin,card_initialSegment hB]
          unfold j₀ at hP
          omega
      refine ⟨hI,?_⟩
      intro x hx
      by_contra! hh
      exact (mem_compl.mp hx) (mem_sdiff.mp (hEq.symm ▸ (mem_compl.mpr hh : x ∈ (initialSegment L B)ᶜ))).1
  have hPos : C.Nonempty := by
    apply card_pos.mp
    rw [restricted_insert_positions_card _ hl,card_initialSegment hB]
    exact Nat.choose_pos hI
  have hInit : insertionTest f X = expectation (slice L l) g := by
    unfold insertionTest expectation
    rw [show (slice L l).card = L.choose l by simp [slice,card_powersetCard],← sum_attach (slice L l) g]
    congr 1
    exact sum_congr rfl fun I _ => by simp only [g,dite_eq_left (mem_slice.mp I.property)]
  have hRest : restrictedInsertion (initialSegment L B) f X = expectation C g := by
    unfold restrictedInsertion expectation
    rw [← sum_attach C g]
    apply congrArg (fun z : ℝ => z/(C.card:ℝ))
    exact sum_congr rfl fun I _ => by simp only [g,dite_eq_left (mem_slice.mp (mem_filter.mp I.property).1)]
  have h0 : j₀ ≤ min B l := le_min (by unfold j₀; omega) (Nat.sub_le _ _)
  have hMean (j : ℕ) : clampedPrefixMean (d := l) (b := B) g j ≤ expectation C g := by
    have hPos' : (naturalRank L l B j₀).Nonempty := hC ▸ hPos
    have he := clamped_prefix_mean_eq hB g hPos'
    rw [hC,← he]
    by_cases hj : j₀ ≤ j
    · exact clamped_prefix_mean_antitone hB hl g hg hj
    · have hj' : j ≤ j₀ := le_of_not_ge hj
      have hmin : min (min B l) j = j := min_eq_right (hj'.trans h0)
      change expectation (naturalRank L l B (max j₀ (min (min B l) j))) g ≤
        expectation (naturalRank L l B (max j₀ (min (min B l) j₀))) g
      rw [hmin, max_eq_left hj', min_eq_right h0, max_self]
  have hLaw := natural_rank_mean_multiplier (d := l) hB g (fun _ => 1)
  simp only [one_mul] at hLaw
  rw [hInit,hRest,hLaw]
  calc
    _ ≤ ∑ j ∈ range (l+1),naturalRankWeight L l B j*expectation C g :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hMean j) (by unfold naturalRankWeight; positivity)
    _ = _ := by rw [← sum_mul,natural_rank_weight_one hl,one_mul]

end Window.Location

namespace Window.Location

open Finset

/-- Maximizing the deletion coordinates dominates the uniform zero
deletion kernel pointwise on the slice. -/
theorem rightmost_deletion_dominates_uniform {L n d : ℕ} (hd : d ≤ n) (hn : n ≤ L)
    (f : Test n) (hf : ShiftedTest (d := d) f) (X : Row L) (hX : X.card = d) :
    deletionTest d f X ≤ rightmostDeletion hd hn f X := by
  let C := (slice L n).filter (fun I => X ⊆ I)
  have hC : C.card = (L-d).choose (n-d) := by
    unfold C slice
    rw [card_filter_powersetCard_subset _ _ _ (subset_univ X) (hX ▸ hd),
      card_univ,Fintype.card_fin,hX]
  have hp : (0:ℝ) < (L-d).choose (n-d) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hn d)
  unfold deletionTest
  change (∑ I ∈ C, _) / _ ≤ _
  apply (div_le_iff₀ hp).2
  rw [← hC,mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro I hI
  have hXI := (mem_filter.mp hI).2
  have hIn := mem_slice.mp (mem_filter.mp hI).1
  rw [dite_eq_left hIn,rightmostDeletion,dite_eq_left hX]
  exact rightmost_zero_deletion_dominates hd hn X hX I hIn hXI f hf

/-- The left spend gives a pointwise improvement over the uniform
round trip on the same shorter mesh. -/
theorem left_spend_dominates_round_trip {L d i B : ℕ} (hB : B ≤ L) (hi : i ≤ B)
    (f : Test L) (hf : ShiftedTest (d := d) f) (X : Row L) (hX : X.card = d) :
    deletionTest d (insertionTest (n := L-i) f) X ≤ leftEndTest (initialSegment L B) (L-i) d f X := by
  unfold leftEndTest deletionTest
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro I hI
  have hXI := (mem_filter.mp hI).2
  have hIn := mem_slice.mp (mem_filter.mp hI).1
  rw [dite_eq_left hIn,dite_eq_left hIn]
  exact prefix_restricted_insertion_dominates_uniform (Nat.sub_le _ _) hB (by omega) _
    ((compression_card _ _ _ hX hXI)) f hf

/-- The right spend gives a pointwise improvement over the uniform
round trip on the same larger mesh. -/
theorem right_spend_dominates_round_trip {L d i : ℕ} (hd : d ≤ L)
    (f : Test L) (hf : ShiftedTest (d := d) f) (X : Row L) (hX : X.card = d) :
    insertionTest (deletionTest (L := L+i) d f) X ≤ rightEndTest i d hd f X := by
  unfold rightEndTest insertionTest
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum fun I _ => rightmost_deletion_dominates_uniform hd (Nat.le_add_right L i) f hf _
    ((card_map _).trans hX)

end Window.Location
