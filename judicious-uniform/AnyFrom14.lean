module

public import AnyFrom24
public import Mathlib.Tactic.IntervalCases
public import LowRank14
public import LowRank15
public import LowRank16
public import LowRank17
public import LowRank18
public import LowRank19
public import LowRank20
public import LowRank21
public import LowRank22
public import LowRank23

@[expose] public section

namespace AllColours

theorem colour_from_14 {r : ℕ} (hr : 14 ≤ r)
    (k : ℕ) (hk : 1 ≤ k) : Colour r k := by
  rcases le_or_gt r 23 with hu|hu
  · apply colour_sparse (by omega) _ _ k hk
    · exact TwoColours.balanced_from_four (by omega)
    · intro a b s h
      interval_cases r
      · exact Bounded.low_rank_14 s h
      · exact Bounded.low_rank_15 s h
      · exact Bounded.low_rank_16 s h
      · exact Bounded.low_rank_17 s h
      · exact Bounded.low_rank_18 s h
      · exact Bounded.low_rank_19 s h
      · exact Bounded.low_rank_20 s h
      · exact Bounded.low_rank_21 s h
      · exact Bounded.low_rank_22 s h
      · exact Bounded.low_rank_23 s h
  exact colour_from_24 (by omega) k hk

end AllColours
