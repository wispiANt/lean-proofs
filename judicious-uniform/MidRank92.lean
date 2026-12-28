module

public import MidRank92Prices
public import MidRank92Checks

@[expose] public section

namespace TwoColours.Cells.MidRank92
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 92 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank92
