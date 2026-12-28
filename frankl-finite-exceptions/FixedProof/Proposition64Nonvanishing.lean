module

public import FixedProof.CapComparisonInRangeThree
public import FixedProof.Proposition64Reduction

@[expose] public section

namespace Last

/-- The nonvanishing-scale case of Proposition 64 from the assigned
curved comparison. Corollary 59 supplies the cap estimate at these cuts. -/
theorem range_three_nonvanishing_of_curved_comparison {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (curve : RangeThreeCurvedComparison r ξ) :
    RangeThreeNonvanishingStep r ξ :=
  range_three_nonvanishing_of_comparisons hr hξ0 hξ1 curve (range_three_cap_upper hr hξ0 hξ1)

end Last
