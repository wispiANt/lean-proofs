module

public import MidRank49Prices
public import MidRank49Checks

@[expose] public section

namespace TwoColours.Cells.MidRank49
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 49 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank49
