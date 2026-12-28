module

public import ExactLow25Prices
public import ExactLow25Checks

@[expose] public section

namespace TwoColours.Cells.ExactLow25
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 25 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.ExactLow25
