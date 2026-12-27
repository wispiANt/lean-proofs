module

public import MidRank47Prices
public import MidRank47Checks

@[expose] public section

namespace TwoColours.Cells.MidRank47
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 47 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank47
