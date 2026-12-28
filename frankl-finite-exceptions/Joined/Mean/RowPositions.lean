module

public import Joined.Mean.Positions
public import Joined.Mean.RowOrder

@[expose] public section

/-! The nested position sets of one row in the two parts, with the designated repeats. -/

open Finset Window Window.Pairs WindowRanks
open scoped Pointwise

namespace WindowMean

section Block
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem trialPrefix_mono (γ : Type*) [Fintype γ] {j k : ℕ} (h : j ≤ k) :
    trialPrefix γ j ⊆ trialPrefix γ k := fun x hx =>
  mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans_le h⟩

theorem blockSet_card_grow (A : Finset α) {n : ℕ} (h : n ≤ (univ \ A).card) :
    (blockSet A true n).card = A.card + n := by
  simp only [blockSet,↓reduceIte]
  rw [card_union_of_disjoint,card_map,trialPrefix_card _ n (by rwa [Fintype.card_coe])]
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨y,-,rfl⟩ := mem_map.mp hy
  exact (mem_sdiff.mp y.2).2 hx

theorem blockSet_card_shrink (A : Finset α) {n : ℕ} (h : n ≤ A.card) :
    (blockSet A false n).card = A.card - n := by
  simp only [blockSet,Bool.false_eq_true,↓reduceIte]
  rw [card_sdiff_of_subset,card_map,trialPrefix_card _ n (by simpa using h)]
  intro x hx
  obtain ⟨y,-,rfl⟩ := mem_map.mp hx
  exact y.2

theorem blockSet_grow_mono (A : Finset α) {j k : ℕ} (h : j ≤ k) :
    blockSet A true j ⊆ blockSet A true k := by
  simp only [blockSet,↓reduceIte]
  exact union_subset_union_right (map_subset_map.mpr (trialPrefix_mono _ h))

theorem blockSet_shrink_mono (A : Finset α) {j k : ℕ} (h : j ≤ k) :
    blockSet A false k ⊆ blockSet A false j := by
  simp only [blockSet,Bool.false_eq_true,↓reduceIte]
  exact sdiff_subset_sdiff Subset.rfl (map_subset_map.mpr (trialPrefix_mono _ h))

theorem blockSet_zero (A : Finset α) (grow : Bool) : blockSet A grow 0 = A := by
  cases grow <;> simp [blockSet,trialPrefix]

/-- A block with a signed change of size. -/
noncomputable def signedBlock (A : Finset α) (i : ℤ) : Finset α :=
  blockSet A (decide (0 ≤ i)) i.natAbs

theorem signedBlock_card (A : Finset α) {i : ℤ} (h : -(A.card : ℤ) ≤ i)
    (h' : A.card + i ≤ Fintype.card α) : ((signedBlock A i).card : ℤ) = A.card + i := by
  unfold signedBlock
  by_cases hi : 0 ≤ i
  · rw [decide_eq_true hi,blockSet_card_grow]
    · push_cast; rw [abs_of_nonneg hi]
    · rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega
  · rw [decide_eq_false hi,blockSet_card_shrink _ (by omega)]
    omega

theorem signedBlock_mono (A : Finset α) {i j : ℤ} (h : i ≤ j) :
    signedBlock A i ⊆ signedBlock A j := by
  unfold signedBlock
  by_cases hi : 0 ≤ i
  · rw [decide_eq_true hi,decide_eq_true (hi.trans h)]
    exact blockSet_grow_mono A (by omega)
  · rw [decide_eq_false hi]
    by_cases hj : 0 ≤ j
    · rw [decide_eq_true hj]
      refine (blockSet_shrink_mono A (Nat.zero_le _)).trans ?_
      rw [blockSet_zero]
      exact (blockSet_zero A true).symm.subset.trans (blockSet_grow_mono A (Nat.zero_le _))
    · rw [decide_eq_false hj]
      exact blockSet_shrink_mono A (by omega)

/-- For the second part the sign is reversed. At offset zero both descriptions are `B`. -/
theorem rowSets_eq {β : Type*} [Fintype β] [DecidableEq β] (A : Finset α) (B : Finset β) (i : ℤ) :
    rowSets A B i = (signedBlock A i,signedBlock B (-i)) := by
  unfold rowSets signedBlock
  refine Prod.ext rfl ?_
  change blockSet B (!decide (0 ≤ i)) i.natAbs = blockSet B (decide (0 ≤ -i)) (-i).natAbs
  rw [Int.natAbs_neg]
  rcases lt_trichotomy i 0 with h | h | h
  · rw [decide_eq_false (not_le.mpr h),decide_eq_true (by omega)]; rfl
  · subst h; simp [blockSet_zero]
  · rw [decide_eq_true h.le,decide_eq_false (by omega)]; rfl

end Block

/-- An enumeration of one part along which the row is a growing initial segment. `R` are the
prescribed labels of the row, `e` the free positions. -/
theorem exists_row_enumeration {a n : ℕ} (e : Fin a ↪ Fin n) (R : Row n)
    (hR : Disjoint (univ.map e) R) (A : Row a) (lo hi : ℤ) (hlo : lo ≤ hi)
    (h₁ : -(A.card : ℤ) ≤ lo) (h₂ : A.card + hi ≤ a) :
    ∃ κ : Equiv.Perm (Fin n), ∀ i ∈ Icc lo hi,
      κ • initialSegment n ((A.card + R.card : ℤ) + i).toNat = (signedBlock A i).map e ∪ R := by
  let S (j : ℕ) : Row n := (signedBlock A ((j:ℤ) - (A.card + R.card))).map e ∪ R
  let l := ((A.card + R.card : ℤ) + lo).toNat
  let h := ((A.card + R.card : ℤ) + hi).toNat
  obtain ⟨κ,hκ⟩ := nested_positions S l h (by omega) (fun j hj => by
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
    change ((signedBlock A _).map e ∪ R).card = j
    rw [card_union_of_disjoint (hR.mono_left (map_subset_map.mpr (subset_univ _))),card_map]
    have := signedBlock_card A (i := (j:ℤ) - (A.card + R.card)) (by omega) (by
      rw [Fintype.card_fin]; omega)
    omega) (fun j _ => union_subset_union_left (map_subset_map.mpr
      (signedBlock_mono A (by push_cast; omega))))
  refine ⟨κ,fun i hi' => ?_⟩
  obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi'
  rw [hκ _ (mem_Icc.mpr ⟨by omega,by omega⟩)]
  change (signedBlock A _).map e ∪ R = _
  rw [show ((((A.card + R.card : ℤ) + i).toNat : ℤ) - (A.card + R.card)) = i by omega]

end WindowMean
