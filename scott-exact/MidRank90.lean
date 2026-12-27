module

public import MidRank90Prices
public import MidRank90Checks

@[expose] public section

namespace TwoColours.Cells.MidRank90
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 90 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank90
