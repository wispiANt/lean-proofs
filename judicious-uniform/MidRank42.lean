module

public import MidRank42Prices
public import MidRank42Checks

@[expose] public section

namespace TwoColours.Cells.MidRank42
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 42 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank42
