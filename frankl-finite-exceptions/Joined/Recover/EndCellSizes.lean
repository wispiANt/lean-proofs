module

public import Joined.Recover.TypedEndPrice

@[expose] public section

open Finset

namespace Window.Recover

/-- The end cells are disjoint when the ends fit inside the row. -/
theorem endCells_disjoint {n r B : ℕ} (hB : 0 < B) (hFit : 2*(B*r) ≤ n) :
    (Set.univ : Set (EndCell B)).PairwiseDisjoint (fun c => (endCell r B c : Row n)) := by
  rintro ⟨b,j⟩ _ ⟨c,k⟩ _ hne
  change Disjoint (endCell r B (b,j) : Row n) (endCell r B (c,k))
  rw [disjoint_left]
  intro x hx hy
  simp only [endCell,mem_filter,mem_univ,true_and] at hx hy
  have hj := (endCut_monotone r B (Nat.lt_iff_add_one_le.mp j.isLt)).trans_eq (endCut_last hB)
  have hk := (endCut_monotone r B (Nat.lt_iff_add_one_le.mp k.isLt)).trans_eq (endCut_last hB)
  by_cases hbc : b = c
  · subst c
    have hne' : j.val ≠ k.val := fun he => hne (congrArg (Prod.mk b) (Fin.ext he))
    rcases lt_or_gt_of_ne hne' with h | h
    · exact (not_lt_of_ge ((endCut_monotone r B (Nat.lt_iff_add_one_le.mp h)).trans hy.1)) hx.2
    · exact (not_lt_of_ge ((endCut_monotone r B (Nat.lt_iff_add_one_le.mp h)).trans hx.1)) hy.2
  · have hx' := hx.2.trans_le hj
    have hy' := hy.2.trans_le hk
    have hxn := x.isLt
    cases b <;> cases c <;> simp [endLabel] at hbc hx' hy'
    all_goals omega

theorem endCell_card {n r B : ℕ} (hB : 0 < B) (hFit : B*r ≤ n) (c : EndCell B) :
    (endCell r B c : Row n).card =
      endCut r B (c.2.val+1)-endCut r B c.2.val := by
  let lo := endCut r B c.2.val
  let hi := endCut r B (c.2.val+1)
  have hHi : hi ≤ n := ((endCut_monotone r B (Nat.lt_iff_add_one_le.mp c.2.isLt)).trans_eq
    (endCut_last hB)).trans hFit
  rw [← card_range (hi-lo)]
  refine card_bij (fun x _ => endLabel n c.1 x-lo) ?_ ?_ ?_
  · intro x hx
    have hx' : lo ≤ endLabel n c.1 x ∧ endLabel n c.1 x < hi := (mem_filter.mp hx).2
    rw [mem_range]
    omega
  · intro x hx y hy he
    have hx' : lo ≤ endLabel n c.1 x := (mem_filter.mp hx).2.1
    have hy' : lo ≤ endLabel n c.1 y := (mem_filter.mp hy).2.1
    have hh : endLabel n c.1 x = endLabel n c.1 y := by omega
    have hx' := x.isLt
    have hy' := y.isLt
    apply Fin.ext
    cases hb : c.1 <;> simp [endLabel,hb] at hh <;> omega
  · intro j hj
    have hj' := mem_range.mp hj
    let z := j+lo
    have hz : z < hi := by dsimp [z]; omega
    let x : Fin n := ⟨if c.1 then n-1-z else z,by
      have := hz.trans_le hHi
      split <;> omega⟩
    have hLabel : endLabel n c.1 x = z := by
      have := hz.trans_le hHi
      unfold endLabel x
      split <;> simp_all <;> omega
    refine ⟨x,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · change lo ≤ endLabel n c.1 x ∧ endLabel n c.1 x < hi
      rw [hLabel]
      exact ⟨by dsimp [z]; omega,hz⟩
    · rw [hLabel]
      simp [z]

theorem endCells_card {n r B : ℕ} (hB : 0 < B) (hFit : 2*(B*r) ≤ n) :
    ((univ : Finset (EndCell B)).biUnion fun c => (endCell r B c : Row n)).card = 2*(B*r) := by
  have hDisj : ((univ : Finset (EndCell B)) : Set (EndCell B)).PairwiseDisjoint
      (fun c => (endCell r B c : Row n)) := by simpa only [coe_univ] using endCells_disjoint hB hFit
  rw [card_biUnion hDisj]
  simp_rw [endCell_card hB (show B*r ≤ n by omega)]
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  have h : (∑ c : Fin (B^2), (endCut r B (c.val+1)-endCut r B c.val)) = B*r := by
    rw [Fin.sum_univ_eq_sum_range (fun c => endCut r B (c+1)-endCut r B c),
      endCut_increment_sum,endCut_last hB]
  change (∑ c : Fin (B^2), (endCut r B (c.val+1)-endCut r B c.val)) +
    (∑ c : Fin (B^2), (endCut r B (c.val+1)-endCut r B c.val)) = _
  rw [h]
  omega

end Window.Recover
