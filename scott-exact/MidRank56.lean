module

public import MidRank56Prices
public import MidRank56Checks

@[expose] public section

namespace TwoColours.Cells.MidRank56
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 56 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank56
