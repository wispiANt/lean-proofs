module

public import ExactLow11Prices
public import ExactLow11Checks

@[expose] public section

namespace TwoColours.Cells.ExactLow11
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 11 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.ExactLow11
