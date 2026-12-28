module

public import MidRank35Prices
public import MidRank35Checks

@[expose] public section

namespace TwoColours.Cells.MidRank35
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 35 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank35
