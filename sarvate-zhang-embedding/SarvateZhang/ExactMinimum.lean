module

public import SarvateZhang.MinimumExtra
public import SarvateZhang.CountingUpTo24
public import SarvateZhang.MixedCounting
public import SarvateZhang.StarCountingZero
public import SarvateZhang.StarCountingTwoFull
public import SarvateZhang.StarCountingFour

@[expose] public section

namespace SarvateZhang

/-- The general counting reduction outside the one remaining size residue. -/
theorem higher_index_counting_bound_except_large_four {m n lam : ℕ}
    (h : OpenClass m n lam) (hn : 11 ≤ n) (hl : 5 ≤ lam)
    (hr : countingBound m n lam ≤ 24 ∨ n-1 < countingBound m n lam ∨
      countingBound m n lam % 6 ≠ 4) :
    IsMinimum m n lam (countingBound m n lam) := by
  by_cases hs : countingBound m n lam ≤ 24 ∨ n-1 < countingBound m n lam
  · exact higher_index_counting_bound_le_24_or_gt_group_size h hn hl hs
  have hmod : countingBound m n lam % 6 ≠ 4 := by tauto
  have hwithin : countingBound m n lam ≤ n-1 := by omega
  have hEven := (countingBound_spec h).1.1
  rcases (show countingBound m n lam % 6 = 0 ∨ countingBound m n lam % 6 = 2 by omega) with h0 | h2
  · rcases h.2.2.2 with h1 | h5
    · exact countingBound_mixed h (by omega) hwithin h0 h1 (by omega)
    · exact countingBound_star_zero h (by omega) hwithin h0 h5
  · rcases h.2.2.2 with h1 | h5
    · exact countingBound_matching_residue h (by omega) hwithin h2 h1
    · exact countingBound_star_two h (by omega) hwithin h2 h5

/-- The two large residue-four allocation constructions suffice to finish
the exact minimum for every admissible input. -/
theorem minimumExtra_of_star_layers
    (one : ∀ {s : ℕ}, s % 6 = 4 → 28 ≤ s →
      NewPairPartition 2 s (2*(s-4)) (· = .star))
    (sat : ∀ {s : ℕ}, s % 6 = 4 → 28 ≤ s →
      NewPairPartition ((s+2)/3) s (s*((s-1)/3)) (· = .star))
    {m n lam : ℕ} (h : OpenClass m n lam) : IsMinimum m n lam (minimumExtra m n lam) := by
  apply minimumExtra_of_middle_attainment _ h
  intro a b l h' hn hl _ hwithin
  by_cases hr : countingBound a b l ≤ 24 ∨ b-1 < countingBound a b l ∨ countingBound a b l % 6 ≠ 4
  · exact (higher_index_counting_bound_except_large_four h' hn hl hr).1
  have hmod : countingBound a b l % 6 = 4 := by by_contra! hm; exact hr (Or.inr (Or.inr hm))
  have hlarge : 28 ≤ countingBound a b l := by omega
  exact (countingBound_star_four_of_layers h' hmod hlarge hwithin hl
    (one hmod hlarge) (sat hmod hlarge)).1

#print axioms higher_index_counting_bound_except_large_four
#print axioms minimumExtra_of_star_layers

end SarvateZhang
