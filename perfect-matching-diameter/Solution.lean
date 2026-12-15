module

public import MatchingDiameter

public section

/-!
# Proved solution

Comparator checks that each declaration below has exactly the statement of its counterpart in
`Challenge.lean` and uses only the permitted axioms. The proofs are in the `MatchingDiameter`
library: `switch_largest` and `bounds` in `MatchingDiameter/Sharp.lean`, `strict_bound` in
`MatchingDiameter/Strict.lean` and `maximizers` in `MatchingDiameter/Small.lean`.
-/

namespace MatchingDiameter

variable {n : ℕ} {μ : Nat.Partition n}

/-- **Conjecture 30** (Conjecture 6.2). For `n ≥ 2` and every relation `μ ≠ [1^n]`, the graph
`X_μ` is connected and its diameter is at most that of the switch graph `X_[2,1^(n-2)]`, whose
diameter is `n - 1`. -/
theorem conjecture30 (hn : 2 ≤ n) (hm : μ.parts ≠ identityType n) :
    (X μ).Connected ∧ (X μ).diam ≤ (X (switch hn)).diam ∧
      (X (switch hn)).diam = n-1 := by
  exact switch_largest hn hm

/-- Uniform bounds: `⌈(n-1)/r⌉ ≤ diam X_μ ≤ min (n-1) (4 ⌈⌊n/2⌋/q⌉)` with `r = rank μ`,
`q = capacity μ`. -/
theorem diameter_bounds (hn : 2 ≤ n) (hm : μ.parts ≠ identityType n) :
    ceil (n-1) (rank μ) ≤ (X μ).diam ∧
    (X μ).diam ≤ min (n-1) (4 * ceil (n/2) (capacity μ)) := by
  exact bounds hn hm

/-- From `n = 5` on, every relation other than the switch has diameter at most `n - 2`. -/
theorem diameter_strict (hn : 5 ≤ n) (hm : μ.parts ≠ identityType n)
    (hns : μ ≠ switch (Nat.le_of_succ_le (Nat.le_of_succ_le (Nat.le_of_succ_le hn)))) :
    (X μ).diam ≤ n-2 := by
  exact strict_bound hn hm hns

/-- The maximizers: diameter `n - 1` exactly for the switch, for `[3]` at `n = 3` and for `[2,2]`
at `n = 4`. -/
theorem diameter_maximizers (hn : 2 ≤ n) (hm : μ.parts ≠ identityType n) :
    (X μ).diam = n-1 ↔ μ = switch hn ∨ (n = 3 ∧ μ.parts = {3}) ∨
      (n = 4 ∧ μ.parts = {2,2}) := by
  exact maximizers hn hm

end MatchingDiameter
