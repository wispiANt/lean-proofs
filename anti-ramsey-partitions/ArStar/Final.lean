module

public import ArStar.Data
public import ArStar.Five
public import ArStar.Seven
public import ArStar.Nine

@[expose] public section

/-! The bound for every `r ≥ 5`. -/

namespace ArStar

open Finset

/-- The bound for all `r ≥ 5`. -/
theorem bound_all {r : ℕ} (hr : 5 ≤ r) : Bound r := by
  rcases Nat.lt_or_ge r 11 with h | h
  · have h7 : Bound 7 := odd3
    have h9 : Bound 9 := odd4
    interval_cases r
    · exact bound_five
    · exact even_step (m := 3) (by norm_num) bound_five
    · exact h7
    · exact even_step (m := 4) (by norm_num) h7
    · exact h9
    · exact even_step (m := 5) (by norm_num) h9
  · exact bound_ge_11 h

end ArStar
