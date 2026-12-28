module

public import Joined.Window.Basic

@[expose] public section

open Finset
open scoped BigOperators

namespace Window

theorem delete_add : Stmt_22_1 := by
  intro a K k D _hmvalid hm hMax
  let b := Split.pure a K
  let keep := D.filter fun X => b.offset X ≤ (k : ℤ)
  let cutoff : ℤ := -(((a.r - 1) * k : ℕ) : ℤ)
  let low := (slice a.n a.d).filter fun X => b.offset X ≤ cutoff
  let E := keep ∪ low
  have hcut : cutoff ≤ (k : ℤ) :=
    (neg_nonpos.mpr (Int.natCast_nonneg _)).trans (Int.natCast_nonneg _)
  have hrow (X : Row a.n) (hX : X ∈ E) : X.card = a.d := by
    rcases mem_union.mp hX with hK | hL
    · exact hMax.2.1.1 X (mem_filter.mp hK).1
    · exact mem_slice.mp (mem_filter.mp hL).1
  have hUpper (X : Row a.n) (hX : X ∈ E) : b.offset X ≤ (k : ℤ) := by
    rcases mem_union.mp hX with hK | hL
    · exact (mem_filter.mp hK).2
    · exact ((mem_filter.mp hL).2).trans hcut
  have hshift : Shifted E := by
    intro X x y hX hx hy hxy
    have hoff : b.offset (rightShift X x y) ≤ b.offset X := by
      unfold Split.offset
      exact sub_le_sub_right (by exact_mod_cast prefixCount_rightShift_le hx hy hxy) _
    rcases mem_union.mp hX with hK | hL
    · exact mem_union_left _ (mem_filter.mpr
        ⟨hMax.1 X x y (mem_filter.mp hK).1 hx hy hxy, hoff.trans ((mem_filter.mp hK).2)⟩)
    · apply mem_union_right
      exact mem_filter.mpr ⟨mem_slice.mpr ((card_rightShift hx hy).trans (hrow X hX)),
        hoff.trans ((mem_filter.mp hL).2)⟩
  have ha : Admissible a E := by
    refine ⟨hrow, fun X hX => ?_⟩
    by_cases hall : ∀ i, X i ∈ D
    · exact hMax.2.1.2 X hall
    · obtain ⟨j, hj⟩ := not_forall.mp hall
      have hlow : b.offset (X j) ≤ cutoff := by
        rcases mem_union.mp (hX j) with he | he
        · exact (hj (mem_filter.mp he).1).elim
        · exact (mem_filter.mp he).2
      have hsum : (∑ i, b.offset (X i)) ≤ 0 := by
        rw [← sum_erase_add _ _ (mem_univ j)]
        calc
          _ ≤ (∑ _i ∈ (univ : Finset (Fin a.r)).erase j, (k : ℤ)) + cutoff :=
            add_le_add (sum_le_sum fun i _ => hUpper (X i) (hX i)) hlow
          _ = 0 := by simp [cutoff, Finset.card_erase_of_mem (mem_univ j)]
      have hcount : (∑ i, prefixCount b.m (X i)) ≤ a.r * K := by
        simp [Split.offset, sum_sub_distrib, b, Split.pure] at hsum
        exact_mod_cast hsum
      exact uncovered_of_prefix_sum a hm X (by
        change a.t + ∑ i, prefixCount b.m (X i) ≤ a.t + a.r * K
        exact Nat.add_le_add_left hcount _)
  have hcard := hMax.2.2 E hshift ha
  have hkeep : keep ⊆ D := filter_subset _ _
  have hsplit : E = keep ∪ (low \ D) := by
    ext X
    simp only [E, mem_union, mem_sdiff]
    constructor
    · rintro (hk | hl)
      · exact Or.inl hk
      · by_cases hd : X ∈ D
        · exact Or.inl (mem_filter.mpr ⟨hd, ((mem_filter.mp hl).2).trans hcut⟩)
        · exact Or.inr ⟨hl, hd⟩
    · rintro (hk | ⟨hl, _⟩)
      · exact Or.inl hk
      · exact Or.inr hl
  have hdisj : Disjoint keep (low \ D) := by
    refine disjoint_left.mpr ?_
    intro X hX hX'
    exact (mem_sdiff.mp hX').2 (hkeep hX)
  rw [hsplit, card_union_of_disjoint hdisj] at hcard
  have hdeleted : (D \ keep).card + keep.card = D.card := card_sdiff_add_card_eq_card hkeep
  have hle : (low \ D).card ≤ (D \ keep).card := by omega
  have hleft : (slice a.n a.d).filter (fun X => X ∉ D ∧ b.offset X ≤ cutoff) = low \ D := by
    ext X
    simp [low, and_comm, and_left_comm]
  have hright : (slice a.n a.d).filter (fun X => X ∈ D ∧ (k : ℤ) < b.offset X) =
      D \ keep := by
    ext X
    by_cases hd : X ∈ D
    · have hsl : X ∈ slice a.n a.d := mem_slice.mpr (hMax.2.1.1 X hd)
      simp [keep, hd, hsl]
    · simp [keep, hd]
  change density (slice a.n a.d) (fun X => X ∉ D ∧ b.offset X ≤ cutoff) ≤
    density (slice a.n a.d) (fun X => X ∈ D ∧ (k : ℤ) < b.offset X)
  unfold density
  rw [hleft, hright]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg _)

end Window
