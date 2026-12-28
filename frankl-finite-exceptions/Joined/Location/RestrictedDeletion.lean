module

public import Joined.Location.CompressionOrder
public import Joined.Location.RestrictedInsertion

@[expose] public section

namespace Window.Location

open Finset

/-- A feasible suffix deletion averages over retained label sets whose
omitted labels all lie in the prescribed suffix. -/
noncomputable def restrictedDeletion {L l : ℕ} (A : Row L) (f : Test l) : Test L :=
  fun Y => ((∑ I ∈ ((slice L l).filter (fun I => Iᶜ ⊆ A)).filter (fun I => Y ⊆ I),
    if hI : I.card = l then f (compression I hI Y) else 0) /
      (((A \ Y).card.choose (L-l)):ℝ))

private theorem retained_inside_prefix {L l : ℕ} (b : ℕ) (hb : b ≤ L)
    (I : Row L) (hI : I.card = l) (hsub : initialSegment L b ⊆ I) (X : Row l) :
    prefixCount b (X.map (I.orderEmbOfFin hI).toEmbedding) = prefixCount b X := by
  let R := I.orderEmbOfFin hI
  have hB : b ≤ l := by
    have h := card_le_card hsub
    rwa [card_initialSegment hb,hI] at h
  have hRank (i : Fin l) : (R i).val < b ↔ i.val < b := by
    have hAt := count_before_order_index I hI i
    constructor
    · intro hi
      have he : prefixCount (R i).val I = (R i).val := by
        unfold prefixCount
        rw [inter_eq_right.mpr (fun x hx => hsub (mem_initialSegment.mpr
          ((mem_initialSegment.mp hx).trans hi))),card_initialSegment (R i).isLt.le]
      change prefixCount (R i).val I = _ at hAt
      omega
    · intro hi
      by_contra! hn
      have hs : initialSegment L b ⊆ I ∩ initialSegment L (R i).val :=
        fun x hx => mem_inter.mpr ⟨hsub hx, mem_initialSegment.mpr
          ((mem_initialSegment.mp hx).trans_le hn)⟩
      have h := card_le_card hs
      rw [card_initialSegment hb] at h
      change b ≤ prefixCount (R i).val I at h
      change prefixCount (R i).val I = _ at hAt
      omega
  unfold prefixCount
  have h : X.map R.toEmbedding ∩ initialSegment L b =
      (X ∩ initialSegment l b).map R.toEmbedding := by
    ext z
    simp only [mem_inter,mem_initialSegment,mem_map]
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,hz⟩
      exact ⟨j,⟨hj,(hRank j).mp hz⟩,rfl⟩
    · rintro ⟨j,⟨hj,hz⟩,rfl⟩
      exact ⟨⟨j,hj,rfl⟩,(hRank j).mpr hz⟩
  change (X.map R.toEmbedding ∩ initialSegment L b).card = _
  rw [h,card_map]

/-- Double-count the choices of deletions on any feasible right-end rank.
The right side is the corresponding shorter rank sum. -/
theorem restricted_deletion_rank_sum {L l d : ℕ} (_hl : l ≤ L) (b a : ℕ) (hb : b ≤ L) (f : Test l) :
    let A := (initialSegment L b)ᶜ
    let C := (slice L l).filter (fun I => Iᶜ ⊆ A)
    (∑ Y ∈ (slice L d).filter (fun Y => prefixCount b Y = a),
      ∑ I ∈ C.filter (fun I => Y ⊆ I),
        if hI : I.card = l then f (compression I hI Y) else 0) =
      (C.card:ℝ)*∑ X ∈ (slice l d).filter (fun X => prefixCount b X = a), f X := by
  intro A C
  conv_lhs => arg 2; ext Y; rw [sum_filter]
  rw [sum_comm]
  have hh (I : Row L) (hI : I ∈ C) :
      (∑ Y ∈ (slice L d).filter (fun Y => prefixCount b Y = a),
        if Y ⊆ I then (if hl : I.card = l then f (compression I hl Y) else 0) else 0) =
        ∑ X ∈ (slice l d).filter (fun X => prefixCount b X = a), f X := by
    have hIl := mem_slice.mp (mem_filter.mp hI).1
    have hIA : initialSegment L b ⊆ I := by
      have h := (mem_filter.mp hI).2
      exact compl_subset_compl.mp (by simpa [A] using h)
    let R := I.orderEmbOfFin hIl
    rw [← sum_filter]
    have hmap : (((slice L d).filter (fun Y => prefixCount b Y = a)).filter (· ⊆ I)) =
        ((slice l d).filter (fun X => prefixCount b X = a)).map
          (Finset.mapEmbedding R.toEmbedding).toEmbedding := by
      ext Y
      simp only [mem_filter,mem_map]
      constructor
      · rintro ⟨⟨hYd,hYrank⟩,hYI⟩
        let X := compression I hIl Y
        have hX := compression_card I Y hIl (mem_slice.mp hYd) hYI
        have hEq := map_compression I hIl Y hYI
        refine ⟨X,⟨mem_slice.mpr hX,?_⟩,hEq⟩
        have he := retained_inside_prefix b hb I hIl hIA X
        rw [hEq,hYrank] at he
        exact he.symm
      · rintro ⟨X,⟨hX,hRank⟩,rfl⟩
        change ((X.map R.toEmbedding ∈ slice L d ∧ prefixCount b (X.map R.toEmbedding) = a)
          ∧ X.map R.toEmbedding ⊆ I)
        refine ⟨⟨mem_slice.mpr (by rw [card_map,mem_slice.mp hX]),?_⟩,?_⟩
        · exact (retained_inside_prefix b hb I hIl hIA X).trans hRank
        · exact fun x hx => by
            obtain ⟨z,_,rfl⟩ := mem_map.mp hx
            exact orderEmbOfFin_mem _ _ _
    rw [hmap,sum_map]
    apply sum_congr rfl
    intro X _
    rw [dite_eq_left hIl]
    exact congrArg f (compression_map I hIl X)
  rw [sum_congr rfl fun I hI => hh I hI,sum_const,nsmul_eq_mul]

/-- On a feasible suffix rank the conditional number of available
deletion masks is constant, giving the exact unnormalized rank law. -/
theorem restricted_deletion_feasible_rank {L l d : ℕ} (hl : l ≤ L) (b a : ℕ)
    (hb : b ≤ l)
    (hQ : L-l ≤ L-b-(d-a)) (f : Test l) :
    let A := (initialSegment L b)ᶜ
    (((L-b-(d-a)).choose (L-l):ℕ):ℝ) *
      (∑ Y ∈ (slice L d).filter (fun Y => prefixCount b Y = a), restrictedDeletion A f Y) =
      (((L-b).choose (L-l):ℕ):ℝ) *
        (∑ X ∈ (slice l d).filter (fun X => prefixCount b X = a), f X) := by
  intro A
  let C := (slice L l).filter (fun I => Iᶜ ⊆ A)
  have hC : C.card = (L-b).choose (L-l) := by
    rw [show C.card = A.card.choose (L-l) from restricted_insert_positions_card A hl]
    simp only [A,card_compl,Fintype.card_fin,card_initialSegment (hb.trans hl)]
  have hcount (Y : Row L) (hY : Y ∈ (slice L d).filter (fun Y => prefixCount b Y = a)) :
      (A \ Y).card = L-b-(d-a) := by
    have h₁ := card_sdiff_add_card_inter Y (initialSegment L b)
    have h₂ := card_sdiff_add_card_inter A Y
    have h₃ : Y \ initialSegment L b = A ∩ Y := by
      ext x
      simp [A,and_comm]
    rw [h₃,show (Y ∩ initialSegment L b).card = a from (mem_filter.mp hY).2,
        mem_slice.mp (mem_filter.mp hY).1] at h₁
    have hAc : A.card = L-b := by
      rw [show A = (initialSegment L b)ᶜ from rfl,card_compl,Fintype.card_fin,
        card_initialSegment (hb.trans hl)]
    omega
  rw [mul_sum, ← hC]
  refine (sum_congr rfl (fun Y hY => ?_)).trans (restricted_deletion_rank_sum hl b a (hb.trans hl) f)
  unfold restrictedDeletion
  rw [hcount Y hY, ← mul_div_assoc]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast (Nat.choose_pos hQ).ne')

end Window.Location
