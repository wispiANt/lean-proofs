module

public import MidRank78Prices
public import MidRank78Checks

@[expose] public section

namespace TwoColours.Cells.MidRank78
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 78 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank78
