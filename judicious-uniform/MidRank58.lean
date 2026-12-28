module

public import MidRank58Prices
public import MidRank58Checks

@[expose] public section

namespace TwoColours.Cells.MidRank58
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 58 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank58
