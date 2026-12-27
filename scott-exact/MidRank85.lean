module

public import MidRank85Prices
public import MidRank85Checks

@[expose] public section

namespace TwoColours.Cells.MidRank85
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 85 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank85
