module

public import MidRank51Prices
public import MidRank51Checks

@[expose] public section

namespace TwoColours.Cells.MidRank51
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 51 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank51
