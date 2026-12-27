module

public import ExactLow19Prices
public import ExactLow19Checks

@[expose] public section

namespace TwoColours.Cells.ExactLow19
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 19 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.ExactLow19
