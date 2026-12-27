module

public import MidRank84Prices
public import MidRank84Checks

@[expose] public section

namespace TwoColours.Cells.MidRank84
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 84 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank84
