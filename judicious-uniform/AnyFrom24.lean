module

public import AnyFrom34
public import Mathlib.Tactic.IntervalCases
public import LowRank24
public import LowRank25
public import LowRank26
public import LowRank27
public import LowRank28
public import LowRank29
public import LowRank30
public import LowRank31
public import LowRank32
public import LowRank33

@[expose] public section

namespace AllColours

theorem colour_from_24 {r : ℕ} (hr : 24 ≤ r)
    (k : ℕ) (hk : 1 ≤ k) : Colour r k := by
  rcases le_or_gt r 33 with hu|hu
  · apply colour_sparse (by omega) _ _ k hk
    · exact TwoColours.balanced_from_four (by omega)
    · intro a b s h
      interval_cases r
      · exact Bounded.low_rank_24 s h
      · exact Bounded.low_rank_25 s h
      · exact Bounded.low_rank_26 s h
      · exact Bounded.low_rank_27 s h
      · exact Bounded.low_rank_28 s h
      · exact Bounded.low_rank_29 s h
      · exact Bounded.low_rank_30 s h
      · exact Bounded.low_rank_31 s h
      · exact Bounded.low_rank_32 s h
      · exact Bounded.low_rank_33 s h
  exact proved_ranks r k (by omega) hk (.inr (by omega))

end AllColours
