module

public import MidRank80Prices
public import MidRank80Checks

@[expose] public section

namespace TwoColours.Cells.MidRank80
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 80 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank80
