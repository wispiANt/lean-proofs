module

public import ExactLow8Prices
public import ExactLow8Checks

@[expose] public section

namespace TwoColours.Cells.ExactLow8
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 8 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.ExactLow8
