module

public import ExactLow15Prices
public import ExactLow15Checks

@[expose] public section

namespace TwoColours.Cells.ExactLow15
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 15 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.ExactLow15
