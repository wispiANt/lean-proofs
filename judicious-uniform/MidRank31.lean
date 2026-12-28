module

public import MidRank31Prices
public import MidRank31Checks

@[expose] public section

namespace TwoColours.Cells.MidRank31
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 31 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank31
