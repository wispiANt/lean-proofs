module

public import MidRank88Prices
public import MidRank88Checks

@[expose] public section

namespace TwoColours.Cells.MidRank88
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 88 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank88
