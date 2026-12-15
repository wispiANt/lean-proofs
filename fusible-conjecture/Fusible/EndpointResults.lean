module

public import Fusible.EndpointAssembly
public import Fusible.FrontierShift

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
noncomputable section

/-- The full height comparison at the first parent above the integer-base band. -/
theorem first_nonintegral_endpoint_height :
    hmax (3073/1024 : ℚ) = hmax (6145/2048 : ℚ)+1 :=
  endpoint_height_of_indexed_checks verified_endpoint_cells

/-- The explicit obstruction at that endpoint is absent. -/
theorem first_frontier_midpoint_missing :
    ¬ IsFusible (3073/1024+Theorem6.bit (hmax (6145/2048)+3)) := by
  intro f
  have excess := first_midpoint_test.2.2.mp f
  have exact_height := first_nonintegral_endpoint_height
  omega

theorem catalog_at_first_successor :
    IsFusible (partner (2049/1024) (S (2049/1024)) (S (3073/1024)) 0) :=
  endpoint_successor_membership_of_indexed_checks verified_endpoint_cells

/-- All occupied arguments strictly below the second limit cutoff have the
canonical partner and its exact height relation, with unrestricted denominators. -/
theorem good_below_second_limit_cutoff : IH FrontierLimitCutoff :=
  good_below_frontier_limit_cutoff first_nonintegral_endpoint_height

/-- The original membership conclusion holds through the second limit
cutoff itself. The cutoff is 3073/1024 + 2*gapOf (6145/2048). -/
theorem conj_7_1_second_limit_cutoff {x y q : ℚ} {n : ℕ} (iv : InIv x y q n)
    (fq : IsFusible q) (bound : q ≤ FrontierLimitCutoff) : IsFusible (partner x y q n) :=
  conj_7_1_through_frontier_limit_cutoff first_nonintegral_endpoint_height iv fq bound

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_nonintegral_endpoint_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_frontier_midpoint_missing
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.catalog_at_first_successor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.good_below_second_limit_cutoff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.conj_7_1_second_limit_cutoff
