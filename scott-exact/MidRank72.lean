module

public import MidRank72Prices
public import MidRank72Checks

@[expose] public section

namespace TwoColours.Cells.MidRank72
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 72 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank72
