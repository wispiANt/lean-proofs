module

public import ExactLow16Prices
public import ExactLow16Checks

@[expose] public section

namespace TwoColours.Cells.ExactLow16
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 16 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.ExactLow16
