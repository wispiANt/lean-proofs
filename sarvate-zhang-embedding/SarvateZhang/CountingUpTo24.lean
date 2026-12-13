module

public import SarvateZhang.SmallCounting
public import SarvateZhang.SixStar
public import SarvateZhang.SmallStarCases
public import SarvateZhang.CountingOrder8
public import SarvateZhang.CountingOrder12
public import SarvateZhang.CountingOrder14
public import SarvateZhang.CountingOrder18
public import SarvateZhang.CountingOrder20
public import SarvateZhang.CountingOrder24
public import SarvateZhang.MatchingResidue

@[expose] public section

namespace SarvateZhang

/-- Attainment through 24 new points, as well as above the old group-size
threshold. -/
theorem higher_index_counting_bound_le_24_or_gt_group_size {m n lam : ℕ}
    (h : OpenClass m n lam) (hn : 11 ≤ n) (hl : 5 ≤ lam)
    (hr : countingBound m n lam ≤ 24 ∨ n - 1 < countingBound m n lam) :
    IsMinimum m n lam (countingBound m n lam) := by
  by_cases hlarge : n - 1 < countingBound m n lam
  · exact countingBound_large_minimum h hn hl hlarge
  have hwithin : countingBound m n lam ≤ n - 1 := by omega
  have hsmall : countingBound m n lam ≤ 24 := hr.resolve_right hlarge
  have hpos := (countingBound_spec h).2.1
  have he := (countingBound_spec h).1.1
  have hlam := h.2.2.2
  rcases (show countingBound m n lam = 2 ∨ countingBound m n lam = 4 ∨
      countingBound m n lam = 6 ∨ countingBound m n lam = 8 ∨
      countingBound m n lam = 10 ∨ countingBound m n lam = 12 ∨
      countingBound m n lam = 14 ∨ countingBound m n lam = 16 ∨
      countingBound m n lam = 18 ∨ countingBound m n lam = 20 ∨
      countingBound m n lam = 22 ∨ countingBound m n lam = 24 by omega) with
    hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs
  · exact isMinimum_of_works h (countingBound_two_works h hs)
  · exact isMinimum_of_works h (countingBound_four_works h hs)
  · rcases hlam with h1 | h5
    · exact countingBound_six_mod_one h hn h1 hs
    · exact countingBound_six_mod_five h hn h5 hs
  · rcases hlam with h1 | h5
    · exact countingBound_eight_mod_one h hn h1 hs
    · exact countingBound_8_mod_five h (by omega) h5 hs
  · exact countingBound_ten h hn hs
  · rcases hlam with h1 | h5
    · exact countingBound_12_mod_one h (by omega) h1 hl hs
    · exact countingBound_12_mod_five h (by omega) h5 hl hs
  · rcases hlam with h1 | h5
    · exact countingBound_matching_residue h (by omega) hwithin (by omega) h1
    · exact countingBound_14_mod_five h (by omega) h5 hs
  · exact countingBound_sixteen_or_twentyTwo h hwithin (Or.inl hs)
  · rcases hlam with h1 | h5
    · exact countingBound_18_mod_one h (by omega) h1 hl hs
    · exact countingBound_18_mod_five h (by omega) h5 hl hs
  · rcases hlam with h1 | h5
    · exact countingBound_matching_residue h (by omega) hwithin (by omega) h1
    · exact countingBound_20_mod_five h (by omega) h5 hs
  · exact countingBound_sixteen_or_twentyTwo h hwithin (Or.inr hs)
  · rcases hlam with h1 | h5
    · exact countingBound_24_mod_one h (by omega) h1 hl hs
    · exact countingBound_24_mod_five h (by omega) h5 hl hs

#print axioms higher_index_counting_bound_le_24_or_gt_group_size

end SarvateZhang
