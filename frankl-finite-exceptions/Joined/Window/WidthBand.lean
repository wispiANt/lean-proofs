module

public import Joined.Window.Ranks

@[expose] public section

open Finset

namespace Window

/-- A subfamily obtained by filtering a block can be counted by its negative
ranks. This keeps the use of the source endpoint explicit in a width move. -/
theorem card_block_filter_eq_sum_ranks (a : Parameters) (K : ℕ)
    (p : Row a.n → Prop) [DecidablePred p] :
    let b := Split.pure a K
    ((block a K).filter p).card =
      ∑ j ∈ Icc (-(K : ℤ)) 0, ((b.rank j).filter p).card := by
  let b := Split.pure a K
  let J := Icc (-(K : ℤ)) 0
  let S := (block a K).filter p
  change S.card = ∑ j ∈ J, ((b.rank j).filter p).card
  have hAll : S.filter (fun X => b.offset X ∈ J) = S := by
    apply filter_eq_self.mpr
    intro X hX
    have h := (mem_block.mp (mem_filter.mp hX).1).2
    apply mem_Icc.mpr
    change -(K : ℤ) ≤ (prefixCount (width a K) X : ℤ) - K ∧
      (prefixCount (width a K) X : ℤ) - K ≤ 0
    omega
  rw [← hAll, ← sum_card_fiberwise_eq_card_filter]
  apply sum_congr rfl
  intro j hj
  congr 1
  ext X
  simp only [S, Split.rank, mem_filter, mem_slice, mem_block]
  have hJ := (mem_Icc.mp hj).2
  change ((_ ∧ _) ∧ _) ∧ (prefixCount (width a K) X : ℤ) - K = j ↔
    (_ ∧ (prefixCount (width a K) X : ℤ) - K = j) ∧ _
  constructor
  · rintro ⟨⟨⟨hSize, _⟩, hp⟩, hOffset⟩
    exact ⟨⟨hSize, hOffset⟩, hp⟩
  · rintro ⟨⟨hSize, hOffset⟩, hp⟩
    exact ⟨⟨⟨hSize, by omega⟩, hp⟩, hOffset⟩

/-- Summing the finite crossing bounds across all source ranks. The boundary
strip uses a per-rank count and the middle band uses a relative bound. -/
theorem block_filter_card_le_of_band_bounds (a : Parameters) (K : ℕ)
    (p : Row a.n → Prop) [DecidablePred p] (near middle tail : Finset ℤ) {U τ : ℝ}
    (hCover : Icc (-(K : ℤ)) 0 ⊆ near ∪ middle ∪ tail)
    (hMiddle : middle ⊆ Icc (-(K : ℤ)) 0) (hτ : 0 ≤ τ)
    (hNear : ∀ j ∈ near, (((Split.pure a K).rank j).card : ℝ) ≤ U)
    (hMid : ∀ j ∈ middle, ((((Split.pure a K).rank j).filter p).card : ℝ) ≤
      τ * ((Split.pure a K).rank j).card) :
    ((block a K).filter p).card ≤
      (near.card : ℝ) * U + τ * (block a K).card +
        ∑ j ∈ tail, (((Split.pure a K).rank j).card : ℝ) := by
  classical
  let b := Split.pure a K
  let f (j : ℤ) : ℝ := ((b.rank j).filter p).card
  let g (j : ℤ) : ℝ := (b.rank j).card
  let J := Icc (-(K : ℤ)) 0
  have fpos (j : ℤ) : 0 ≤ f j := Nat.cast_nonneg _
  have gpos (j : ℤ) : 0 ≤ g j := Nat.cast_nonneg _
  have hSub (j : ℤ) : f j ≤ g j := by
    dsimp [f, g]
    exact_mod_cast card_le_card (filter_subset p (b.rank j))
  have hs (S T : Finset ℤ) : ∑ j ∈ S ∪ T, f j ≤ ∑ j ∈ S, f j + ∑ j ∈ T, f j := by
    rw [← sum_union_inter]
    have h0 := sum_nonneg (fun j (_ : j ∈ S ∩ T) => fpos j)
    linarith
  have hSum : ((block a K).filter p).card = ∑ j ∈ J, f j := by
    dsimp [J, f, b]
    exact_mod_cast card_block_filter_eq_sum_ranks a K p
  have hRankSum : ((block a K).card : ℝ) = ∑ j ∈ J, g j := by
    dsimp [J, g, b]
    have h := card_block_filter_eq_sum_ranks a K (fun _ => True)
    simp only [filter_true] at h
    exact_mod_cast h
  have hτSum : ∑ j ∈ middle, f j ≤ τ * (block a K).card := by
    rw [hRankSum]
    refine (sum_le_sum hMid).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hMiddle (fun j _ _ => gpos j)) hτ
  have hNearSum : ∑ j ∈ near, f j ≤ (near.card : ℝ) * U := by
    simpa using sum_le_sum (fun j hj => (hSub j).trans (hNear j hj))
  rw [hSum]
  calc
    _ ≤ ∑ j ∈ near ∪ middle ∪ tail, f j :=
      sum_le_sum_of_subset_of_nonneg hCover (fun j _ _ => fpos j)
    _ ≤ (∑ j ∈ near, f j) + (∑ j ∈ middle, f j) + ∑ j ∈ tail, f j :=
      (hs _ _).trans (add_le_add (hs _ _) (le_refl _))
    _ ≤ _ := add_le_add (add_le_add hNearSum hτSum) (sum_le_sum (fun j _ => hSub j))

end Window
