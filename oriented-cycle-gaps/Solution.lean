module

public import Assemble

@[expose] public section

namespace YK3

/-- A fractional and integral quadratic gap on oriented graphs at every
sufficiently large order for each fixed length and coefficient. -/
theorem oriented_gap (k : ℕ) (hk : 3 ≤ k) (C : ℝ) (hc : 0 < C)
    (hlt : C < threshold k) : Gap k C :=
  full k hk C hc hlt

/-- The triangle coefficient of McDonald, Puleo and Tennenhouse. -/
theorem triangle_gap : Gap 3 (3 / 2) :=
  triangle_of_target full

/-- All triangle coefficients strictly below 189/125. -/
theorem triangle_range (C : ℝ) (hlt : C < 189 / 125) : Gap 3 C :=
  triangle_all_of_target full C hlt

/-- Yuster's coefficient at every fixed length at least three. -/
theorem half_gap (k : ℕ) (hk : 3 ≤ k) : Gap k ((k : ℝ) / 2) :=
  all_half_of_target full k hk

end YK3
