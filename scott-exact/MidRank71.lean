module

public import MidRank71Prices
public import MidRank71Checks

@[expose] public section

namespace TwoColours.Cells.MidRank71
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 71 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank71
