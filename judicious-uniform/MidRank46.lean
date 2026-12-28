module

public import MidRank46Prices
public import MidRank46Checks

@[expose] public section

namespace TwoColours.Cells.MidRank46
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 46 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank46
