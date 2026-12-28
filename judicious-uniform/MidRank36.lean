module

public import MidRank36Prices
public import MidRank36Checks

@[expose] public section

namespace TwoColours.Cells.MidRank36
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 36 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank36
