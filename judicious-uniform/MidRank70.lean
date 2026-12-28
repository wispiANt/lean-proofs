module

public import MidRank70Prices
public import MidRank70Checks

@[expose] public section

namespace TwoColours.Cells.MidRank70
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 70 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank70
