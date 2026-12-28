module

public import MidRank38Prices
public import MidRank38Checks

@[expose] public section

namespace TwoColours.Cells.MidRank38
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 38 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank38
