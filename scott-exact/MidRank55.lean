module

public import MidRank55Prices
public import MidRank55Checks

@[expose] public section

namespace TwoColours.Cells.MidRank55
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 55 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank55
