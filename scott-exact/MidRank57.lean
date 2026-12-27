module

public import MidRank57Prices
public import MidRank57Checks

@[expose] public section

namespace TwoColours.Cells.MidRank57
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 57 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank57
