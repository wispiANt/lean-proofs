module

public import MidRank81Prices
public import MidRank81Checks

@[expose] public section

namespace TwoColours.Cells.MidRank81
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 81 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank81
