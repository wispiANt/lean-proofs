module

public import Joined.Location.EndAdmissibility
public import Joined.Location.FallbackDeletion
public import Joined.Location.PrecisionPlacement
public import Joined.Location.RestrictedDeletion

@[expose] public section

namespace Window.Location

open Finset

noncomputable def rightmostDeletion {L n d : ℕ} (hd : d ≤ n) (hn : n ≤ L)
    (f : Test n) : Test L :=
  fun X => if hX : X.card = d then
    let J : Row (L-d) := univ.filter fun i => n-d ≤ i.val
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
    f (compression U hU X)
  else 0

theorem rightmost_deletion_dominates_restricted {L n d : ℕ} (hd : d ≤ n) (hn : n ≤ L)
    (A X : Row L) (hX : X.card = d) (hA : L-n ≤ (A \ X).card)
    (f : Test n) (hf : ShiftedTest (d := d) f) :
    restrictedDeletion A f X ≤ rightmostDeletion hd hn f X := by
  let C := ((slice L n).filter (fun I => Iᶜ ⊆ A)).filter (fun I => X ⊆ I)
  have hC : C.card = (A \ X).card.choose (L-n) := by
    rw [← card_map (complPerm L).toEmbedding, complement_restricted_containing A X hn,
      card_powersetCard]
  have hp : (0:ℝ) < (A \ X).card.choose (L-n) := by exact_mod_cast Nat.choose_pos hA
  unfold restrictedDeletion
  change (∑ I ∈ C, _) / _ ≤ _
  apply (div_le_iff₀ hp).2
  rw [← hC,mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro I hI
  have hXI := (mem_filter.mp hI).2
  have hIn := mem_slice.mp (mem_filter.mp (mem_filter.mp hI).1).1
  rw [dite_eq_left hIn,rightmostDeletion,dite_eq_left hX]
  exact rightmost_zero_deletion_dominates hd hn X hX I hIn hXI f hf

/-- A right-end insertion followed by deletion of the last zeros. The
two nested operations move a one to the right by at most the number
of insertions. -/
noncomputable def rightEndTest {L : ℕ} (i d : ℕ) (hd : d ≤ L) (f : Test L) : Test L :=
  insertionTest (rightmostDeletion hd (Nat.le_add_right L i) f)

theorem right_end_test_dominated {L d i h : ℕ} (hd : d ≤ L) (hi : i ≤ h)
    (X : Row L) (hX : X.card = d) (f : Test L) (hf : ShiftedTest (d := d) f) :
    rightEndTest i d hd f X ≤ f (cappedPlacementRow hd h X hX) := by
  let A := (slice (L+i) L).attach
  let G := f (cappedPlacementRow hd h X hX)
  have hA : (A.card:ℝ) = (L+i).choose L := by
    unfold A
    rw [card_attach,slice,card_powersetCard,card_univ,Fintype.card_fin]
  have hp : (0:ℝ) < (L+i).choose L := by exact_mod_cast Nat.choose_pos (Nat.le_add_right L i)
  unfold rightEndTest insertionTest
  change (∑ I ∈ A, _) / _ ≤ G
  apply (div_le_iff₀ hp).2
  rw [← hA,mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro I _
  let R := I.val.orderEmbOfFin (mem_slice.mp I.property)
  let Y := X.map R.toEmbedding
  have hY : Y.card = d := by rw [show Y = X.map R.toEmbedding from rfl,card_map,hX]
  change rightmostDeletion hd (Nat.le_add_right L i) f Y ≤ G
  rw [rightmostDeletion,dite_eq_left hY]
  let J : Row (L+i-d) := univ.filter fun j => L-d ≤ j.val
  let U := retainByZeroOrdinals Y hY J
  have hU : U.card = L := by
    unfold U retainByZeroOrdinals
    rw [card_compl,card_map,Fintype.card_fin]
    have he : L-d = (L+i-d)-i := by omega
    rw [show J.card = i by
      dsimp [J]
      rw [he]
      exact rightmost_ordinals_card (by omega)]
    omega
  have hYU : Y ⊆ U := by
    intro y hy
    apply mem_compl.mpr
    intro h
    obtain ⟨j,_,rfl⟩ := mem_map.mp h
    exact (mem_compl.mp (orderEmbOfFin_mem _ _ _)) hy
  let P := compression U hU Y
  let u := U.orderEmbOfFin hU
  let x := X.orderEmbOfFin hX
  let p := P.orderEmbOfFin (compression_card _ _ _ hY hYU)
  have hEq : (fun k => R (x k)) = Y.orderEmbOfFin hY := by
    apply orderEmbOfFin_unique hY _ (R.strictMono.comp x.strictMono)
    intro j
    exact mem_map.mpr ⟨x j,orderEmbOfFin_mem _ _ _,rfl⟩
  have hEq' : (fun k => u (p k)) = Y.orderEmbOfFin hY := by
    apply orderEmbOfFin_unique hY _ (u.strictMono.comp p.strictMono)
    intro j
    rw [← map_compression U hU Y hYU]
    exact mem_map.mpr ⟨p j,orderEmbOfFin_mem _ _ _,rfl⟩
  change f P ≤ G
  rw [← image_orderEmbOfFin_univ P (compression_card _ _ _ hY hYU)]
  refine capped_end_test_dominates hd h x x.strictMono p p.strictMono (fun k => ?_) f hf
  have h₁ := embedding_position_le u (p k)
  have h₂ := ordered_embedding_shift_le R (Nat.le_add_right L i) (x k)
  rw [show u (p k) = R (x k) from congrFun (hEq'.trans hEq.symm) k] at h₁
  omega

theorem right_end_test_mean {L d i : ℕ} (hd : d ≤ L) (f : Test L) :
    expectation (slice L d) (rightEndTest i d hd f) =
      expectation (slice (L+i) d) (rightmostDeletion hd (Nat.le_add_right L i) f) :=
  insertion_test_mean hd (Nat.le_add_right L i) _

/-- The realized right-end gain pays the entire feasible-rank
contribution of the enlarged slice. -/
theorem right_end_feasible_rank_ge {L d i b a : ℕ} (hd : d ≤ L) (hb : b ≤ L)
    (hQ : i ≤ L+i-b-(d-a)) (f : Test L) (hf : ShiftedTest (d := d) f) :
    (((L+i-b).choose i:ℕ):ℝ) *
      (∑ X ∈ (slice L d).filter (fun X => prefixCount b X = a), f X) ≤
      (((L+i-b-(d-a)).choose i:ℕ):ℝ) *
        (∑ Y ∈ (slice (L+i) d).filter (fun Y => prefixCount b Y = a),
          rightmostDeletion hd (Nat.le_add_right L i) f Y) := by
  let A := (initialSegment (L+i) b)ᶜ
  have he : L+i-L = i := by omega
  have h := restricted_deletion_feasible_rank (d := d) (Nat.le_add_right L i) b a hb
    (by rwa [he]) f
  simp only [he] at h
  change _ * (∑ Y ∈ _, restrictedDeletion A f Y) = _ at h
  rw [← h]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro Y hY
  have hYd := mem_slice.mp (mem_filter.mp hY).1
  have hYa := (mem_filter.mp hY).2
  have h₁ := card_sdiff_add_card_inter Y (initialSegment (L+i) b)
  have h₂ := card_sdiff_add_card_inter A Y
  have h₃ : Y \ initialSegment (L+i) b = A ∩ Y := by ext x; simp [A,and_comm]
  rw [h₃,show (Y ∩ initialSegment (L+i) b).card = a from hYa,hYd] at h₁
  have hAc : A.card = L+i-b := by
    unfold A
    rw [card_compl,Fintype.card_fin,card_initialSegment (hb.trans (Nat.le_add_right _ _))]
  have hcard : (A \ Y).card = L+i-b-(d-a) := by omega
  exact rightmost_deletion_dominates_restricted hd (Nat.le_add_right _ _) A Y hYd
    (by rw [hcard,he]; exact hQ) f hf

end Window.Location
