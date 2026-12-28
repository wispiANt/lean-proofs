module

public import MidRank34Prices
public import MidRank34Checks

@[expose] public section

namespace TwoColours.Cells.MidRank34
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 34 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank34
