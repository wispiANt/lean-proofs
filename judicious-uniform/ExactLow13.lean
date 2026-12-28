module

public import ExactLow13Prices
public import ExactLow13Checks

@[expose] public section

namespace TwoColours.Cells.ExactLow13
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 13 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.ExactLow13
