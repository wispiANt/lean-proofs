module

public import AnyFrom14
public import Mathlib.Tactic.IntervalCases
public import LowRank4
public import LowRank5
public import LowRank6
public import LowRank7
public import LowRank8
public import LowRank9
public import LowRank10
public import LowRank11
public import LowRank12
public import LowRank13

@[expose] public section

namespace AllColours

theorem colour_from_4 {r : ℕ} (hr : 4 ≤ r)
    (k : ℕ) (hk : 1 ≤ k) : Colour r k := by
  rcases le_or_gt r 13 with hu|hu
  · apply colour_sparse (by omega) _ _ k hk
    · exact TwoColours.balanced_from_four (by omega)
    · intro a b s h
      interval_cases r
      · exact Bounded.low_rank_4 s h
      · exact Bounded.low_rank_5 s h
      · exact Bounded.low_rank_6 s h
      · exact Bounded.low_rank_7 s h
      · exact Bounded.low_rank_8 s h
      · exact Bounded.low_rank_9 s h
      · exact Bounded.low_rank_10 s h
      · exact Bounded.low_rank_11 s h
      · exact Bounded.low_rank_12 s h
      · exact Bounded.low_rank_13 s h
  exact colour_from_14 (by omega) k hk

end AllColours
