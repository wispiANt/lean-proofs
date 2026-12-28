module

public import ExactLow14Prices
public import ExactLow14Checks

@[expose] public section

namespace TwoColours.Cells.ExactLow14
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 14 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.ExactLow14
