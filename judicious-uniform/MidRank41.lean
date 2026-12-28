module

public import MidRank41Prices
public import MidRank41Checks

@[expose] public section

namespace TwoColours.Cells.MidRank41
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 41 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank41
