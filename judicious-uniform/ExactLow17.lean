module

public import ExactLow17Prices
public import ExactLow17Checks

@[expose] public section

namespace TwoColours.Cells.ExactLow17
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 17 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.ExactLow17
