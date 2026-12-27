module

public import MidRank60Prices
public import MidRank60Checks

@[expose] public section

namespace TwoColours.Cells.MidRank60
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 60 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank60
