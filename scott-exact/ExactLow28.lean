module

public import ExactLow28Prices
public import ExactLow28Checks

@[expose] public section

namespace TwoColours.Cells.ExactLow28
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 28 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.ExactLow28
