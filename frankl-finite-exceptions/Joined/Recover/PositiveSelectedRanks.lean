module

public import Joined.Recover.RankEventSum
public import Joined.Recover.TiltSelection

@[expose] public section

open Finset Classical

namespace Window.Recover

theorem pure_centered_rank (a : Parameters) (J : ℕ) (hr : 0 < a.r)
    (X : Row a.n) :
    centeredAtWidth a X (width a J) = ((prefixCount (width a J) X : ℕ) : ℝ)-J := by
  unfold centeredAtWidth
  rw [width,Nat.cast_add,Nat.cast_mul]
  have hr' : (a.r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  field_simp [hr'] <;> ring

set_option maxHeartbeats 1150000 in
/-- The extra rows have positive rank by the pure block definition,
and their rank is at most the selection cutoff. -/
theorem selected_extra_rank_sum {a : Parameters} {D : Family a.n} {J : ℕ}
    {H s ε η : ℝ} (hJ : J ≤ a.d) (hr : 0 < a.r) (hv : 0 < a.ϑ)
    (hSlice : D ⊆ slice a.n a.d) (sel : TiltSelection a D J H s ε η) :
    let b := Split.pure a J
    let I := (range (a.d-J+1)).filter (fun j : ℕ => 0<j ∧ a.ϑ*j ≤ s)
    (((sel.family \ block a J).card : ℝ)/(slice a.n a.d).card) =
      ∑ j ∈ I, b.W (j : ℤ)*density (b.rank (j : ℤ)) (· ∈ (sel.family \ block a J)) := by
  classical
  dsimp only
  let b := Split.pure a J
  let I := (range (a.d-J+1)).filter (fun j : ℕ => 0<j ∧ a.ϑ*j ≤ s)
  let R := sel.family \ block a J
  let P (X : Row a.n) := X ∈ R
  let f (j : ℤ) := b.W j*density (b.rank j) P
  have hR : R ⊆ slice a.n a.d := sdiff_subset.trans (sel.subset.trans hSlice)
  have hRank (j : ℤ) (X : Row a.n) (hX : X ∈ b.rank j) (hP : P X) :
      0 < j ∧ a.ϑ*(j : ℝ) ≤ s := by
    obtain ⟨hx,hnot⟩ := Finset.mem_sdiff.mp hP
    have hPre : J < prefixCount (width a J) X := by
      by_contra! h
      exact hnot (mem_filter.mpr ⟨hSlice (sel.subset hx),h⟩)
    have hOff : ((prefixCount (width a J) X : ℕ) : ℤ)-J=j := (mem_filter.mp hX).2
    refine ⟨by omega,?_⟩
    have hu := sel.rankUpper X hx
    rw [pure_centered_rank a J hr X] at hu
    have he : (prefixCount (width a J) X : ℝ)-J = j := by exact_mod_cast hOff
    rw [he] at hu
    have hh := (le_div_iff₀ hv).mp hu
    nlinarith only [hh]
  have hZero (j : ℤ) (hj : ¬(0 < j ∧ a.ϑ*(j : ℝ) ≤ s)) : f j=0 := by
    have he : (b.rank j).filter P=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro X hx
      obtain ⟨hX,hP⟩ := mem_filter.mp hx
      exact hj (hRank j X hX hP)
    unfold f density
    rw [he,card_empty,Nat.cast_zero,zero_div,mul_zero]
  have h := event_count_over_ranks b P
  have he : (slice a.n a.d).filter P=R := filter_mem_eq_inter.trans (inter_eq_right.mpr hR)
  rw [he] at h
  change (R.card : ℝ)/(slice a.n a.d).card = ∑ k ∈ range (a.d+1), f ((k : ℤ)-J) at h
  rw [h]
  let I' := (range (a.d+1)).filter (fun k : ℕ => J < k ∧ a.ϑ*((k : ℝ)-J) ≤ s)
  have hSum : ∑ k ∈ range (a.d+1), f ((k : ℤ)-J) =
      ∑ k ∈ I', f ((k : ℤ)-J) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro k hk hki
    apply hZero
    intro h
    apply hki
    refine mem_filter.mpr ⟨hk,by omega,?_⟩
    exact_mod_cast h.2
  rw [hSum]
  symm
  change (∑ j ∈ I, f (j : ℤ)) = ∑ k ∈ I', f ((k : ℤ)-J)
  refine sum_bij (fun j _ => J+j) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hj₀,hj₁,hj₂⟩ := mem_filter.mp hj
    have hR := mem_range.mp hj₀
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega),by omega,?_⟩
    push_cast
    simpa only [add_sub_cancel_left] using hj₂
  · intro j _ k _ he
    omega
  · intro k hk
    obtain ⟨hk₀,hkJ,hkT⟩ := mem_filter.mp hk
    have hR := mem_range.mp hk₀
    refine ⟨k-J,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,?_⟩,by omega⟩
    rwa [Nat.cast_sub hkJ.le]
  · intro j hj
    have he : ((J+j : ℕ) : ℤ)-J=j := by omega
    rw [he]

end Window.Recover
