module

public import ExactLow7Prices
public import ExactLow7Checks

@[expose] public section

namespace TwoColours.Cells.ExactLow7
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 7 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.ExactLow7
