module

public import MidRank59Prices
public import MidRank59Checks

@[expose] public section

namespace TwoColours.Cells.MidRank59
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 59 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank59
