module

public import MidRank54Prices
public import MidRank54Checks

@[expose] public section

namespace TwoColours.Cells.MidRank54
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 54 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank54
