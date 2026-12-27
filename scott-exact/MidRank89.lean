module

public import MidRank89Prices
public import MidRank89Checks

@[expose] public section

namespace TwoColours.Cells.MidRank89
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 89 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank89
