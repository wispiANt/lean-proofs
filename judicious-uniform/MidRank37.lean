module

public import MidRank37Prices
public import MidRank37Checks

@[expose] public section

namespace TwoColours.Cells.MidRank37
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 37 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank37
