module

public import MidRank44Prices
public import MidRank44Checks

@[expose] public section

namespace TwoColours.Cells.MidRank44
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 44 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank44
