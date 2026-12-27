module

public import ExactLow29Prices
public import ExactLow29Checks

@[expose] public section

namespace TwoColours.Cells.ExactLow29
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 29 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.ExactLow29
