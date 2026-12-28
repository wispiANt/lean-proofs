module

public import Joined.Location.ExpansionOrder
public import Joined.Location.RightEndCovariance
public import Joined.Location.RightExtremeRegression
public import Joined.Location.SuffixRankLaw

@[expose] public section

namespace Window.Location

open Finset

/-- Retaining a co-singleton and compressing is ordinary single-label deletion. -/
theorem compression_erase_eq_deleteAt {M : ℕ} (z : Fin (M+1)) (X : Row (M+1))
    (hz : z ∉ X) :
    compression ((univ : Row (M+1)).erase z) (by simp) X = deleteAt z X := by
  let A := (univ : Row (M+1)).erase z
  have hA : A.card = M := by simp [A]
  have hEmb : A.orderEmbOfFin hA = Fin.succAboveOrderEmb z := by
    symm
    apply orderEmbOfFin_unique'
    intro j
    change z.succAbove j ∈ A
    simp only [A,mem_erase,mem_univ,and_true]
    exact Fin.succAbove_ne z j
  have hSub : X ⊆ A := fun x hx => mem_erase.mpr ⟨fun h => hz (h ▸ hx),mem_univ _⟩
  apply Finset.map_injective (f := z.succAboveEmb)
  have h := map_compression A hA X hSub
  rw [hEmb] at h
  exact h.trans (deleteAt_map z X hz).symm

/-- If a suffix has no remaining zero, its single fallback output
dominates the rightmost-deletion comparison. -/
theorem full_suffix_dominates_rightmost {M d b : ℕ} (hd : d ≤ M)
    (f : Test M) (hf : ShiftedTest (d := d) f) (X : Row (M+1)) (hX : X.card = d)
    (hFilled : ∀ x : Fin (M+1), b ≤ x.val → x ∈ X) :
    rightmostDeletion hd (Nat.le_succ M) f X ≤ suffixExpansion b f X := by
  let J : Row (M+1-d) := univ.filter fun i => M-d ≤ i.val
  let A := retainByZeroOrdinals X hX J
  have hA : A.card = M := by
    unfold A retainByZeroOrdinals
    rw [card_compl,card_map,Fintype.card_fin]
    have hJ : J.card = 1 := by
      unfold J
      rw [show M-d = (M+1-d)-1 by omega]
      exact rightmost_ordinals_card (by omega)
    omega
  have hSub : X ⊆ A := by
    intro x hx
    apply mem_compl.mpr
    intro h
    obtain ⟨z,_,rfl⟩ := mem_map.mp h
    exact (mem_compl.mp (orderEmbOfFin_mem _ _ _)) hx
  have hc : Aᶜ.card = 1 := by rw [card_compl,Fintype.card_fin,hA]; omega
  obtain ⟨z,hz⟩ := card_eq_one.mp hc
  have hZ : z ∉ X := fun hz' => (mem_compl.mp (by rw [hz]; simp)) (hSub hz')
  have hErase : A = (univ : Row (M+1)).erase z := by
    rw [← compl_compl A,hz]
    ext x
    simp
  have hComp :
      compression A hA X = deleteAt z X := by
    have he (T : Row (M+1)) (hT : T.card = M) (hEq : T = (univ : Row (M+1)).erase z) :
        compression T hT X = deleteAt z X := by
      subst T
      exact compression_erase_eq_deleteAt z X hZ
    exact he A hA hErase
  have hXc : 0 < Xᶜ.card := by rw [card_compl,Fintype.card_fin,hX]; omega
  unfold rightmostDeletion
  rw [dite_eq_left hX]
  change f (compression A hA X) ≤ _
  rw [hComp]
  exact suffix_expansion_full_suffix b f hf X hX hXc hFilled z hZ

/-- On a surplus rank of the single expansion, every suffix label is
present, so the fallback comparison applies to its whole conditional law. -/
theorem suffix_expansion_surplus_rank {M d b j : ℕ} (hd : d ≤ M) (hb : b ≤ M)
    (hjd : j ≤ d) (hFit : d-j ≤ M+1-b) (hSup : M-b < d-j)
    (f : Test M) (hf : ShiftedTest (d := d) f) :
    expectation (naturalRank M d b (d-(M-b))) f ≤
      expectation (naturalRank (M+1) d b j) (suffixExpansion b f) := by
  have hh := right_surplus_rank_actual (i := 1) hd hb hjd hFit hSup f hf
  refine hh.trans ?_
  unfold expectation
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro X hX
  obtain ⟨hXd,hXj⟩ := mem_filter.mp hX
  have hC := mem_slice.mp hXd
  let A := (initialSegment (M+1) b)ᶜ
  have hAC : A.card = M+1-b := by unfold A; rw [card_compl,Fintype.card_fin,card_initialSegment (by omega)]
  have hCards : (X ∩ A).card = A.card := by
    rw [hAC,suffix_count_inter_compl X hC,hXj]
    omega
  have he : X ∩ A = A := eq_of_subset_of_card_le inter_subset_right hCards.ge
  apply full_suffix_dominates_rightmost hd f hf X hC
  intro x hx
  have hxA : x ∈ A := mem_compl.mpr (fun hn => (not_lt_of_ge hx) (mem_initialSegment.mp hn))
  rw [← he] at hxA
  exact (mem_inter.mp hxA).1

end Window.Location
