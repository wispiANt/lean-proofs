module

public import MidRank75Prices
public import MidRank75Checks

@[expose] public section

namespace TwoColours.Cells.MidRank75
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 75 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank75
