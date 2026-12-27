module

public import MidRank93Prices
public import MidRank93Checks

@[expose] public section

namespace TwoColours.Cells.MidRank93
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 93 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank93
