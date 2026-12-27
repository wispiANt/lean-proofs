module

public import ExactLow23Prices
public import ExactLow23Checks

@[expose] public section

namespace TwoColours.Cells.ExactLow23
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 23 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.ExactLow23
