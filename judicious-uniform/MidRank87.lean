module

public import MidRank87Prices
public import MidRank87Checks

@[expose] public section

namespace TwoColours.Cells.MidRank87
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 87 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank87
