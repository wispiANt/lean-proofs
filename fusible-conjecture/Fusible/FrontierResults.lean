module

public import Fusible.EndpointResults
public import Fusible.FrontierRankThree

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
noncomputable section

/-- The exact height of the first accumulation after the nonintegral endpoint. -/
theorem second_limit_exact_height :
    hmax FrontierLimitCutoff = hmax (6145/2048 : ℚ) + 2 :=
  frontier_limit_cutoff_good_iff_height.mp
    (frontier_limit_cutoff_good first_nonintegral_endpoint_height)

/-- The rank-three cutoff is itself an occupied limit. -/
theorem third_cutoff_is_limit : Limit FrontierRankThreeCutoff :=
  frontier_rank_three_cutoff_limit first_nonintegral_endpoint_height

/-- The height identity holds at every occupied argument strictly below the cutoff. -/
theorem good_below_third_limit_cutoff : IH FrontierRankThreeCutoff :=
  good_below_frontier_rank_three first_nonintegral_endpoint_height

/-- Conjecture 7.1 on the closed interval through the rank-three cutoff. -/
theorem conj_7_1_third_limit_cutoff {x y q : ℚ} {n : ℕ} (iv : InIv x y q n)
    (fq : IsFusible q) (bound : q ≤ FrontierRankThreeCutoff) : IsFusible (partner x y q n) :=
  conj_7_1_through_frontier_rank_three first_nonintegral_endpoint_height iv fq bound

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.second_limit_exact_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.third_cutoff_is_limit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.good_below_third_limit_cutoff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.conj_7_1_third_limit_cutoff
