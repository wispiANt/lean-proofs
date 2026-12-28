module

public import ExactLow50Prices
public import ExactLow50Checks

@[expose] public section

namespace TwoColours.Cells.ExactLow50
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 50 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.ExactLow50
