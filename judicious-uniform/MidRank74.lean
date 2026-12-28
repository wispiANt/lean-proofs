module

public import MidRank74Prices
public import MidRank74Checks

@[expose] public section

namespace TwoColours.Cells.MidRank74
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 74 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank74
