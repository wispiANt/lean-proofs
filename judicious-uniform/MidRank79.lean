module

public import MidRank79Prices
public import MidRank79Checks

@[expose] public section

namespace TwoColours.Cells.MidRank79
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 79 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank79
