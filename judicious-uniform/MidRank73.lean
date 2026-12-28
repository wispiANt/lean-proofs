module

public import MidRank73Prices
public import MidRank73Checks

@[expose] public section

namespace TwoColours.Cells.MidRank73
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 73 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank73
