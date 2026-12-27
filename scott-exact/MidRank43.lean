module

public import MidRank43Prices
public import MidRank43Checks

@[expose] public section

namespace TwoColours.Cells.MidRank43
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 43 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank43
