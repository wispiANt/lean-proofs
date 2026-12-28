module

public import MidRank52Prices
public import MidRank52Checks

@[expose] public section

namespace TwoColours.Cells.MidRank52
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 52 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank52
