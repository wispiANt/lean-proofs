module

public import ExactLow18Prices
public import ExactLow18Checks

@[expose] public section

namespace TwoColours.Cells.ExactLow18
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 18 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.ExactLow18
