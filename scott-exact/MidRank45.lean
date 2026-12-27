module

public import MidRank45Prices
public import MidRank45Checks

@[expose] public section

namespace TwoColours.Cells.MidRank45
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 45 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank45
