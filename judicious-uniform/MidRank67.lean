module

public import MidRank67Prices
public import MidRank67Checks

@[expose] public section

namespace TwoColours.Cells.MidRank67
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 67 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank67
