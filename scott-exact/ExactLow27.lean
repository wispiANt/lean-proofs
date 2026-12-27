module

public import ExactLow27Prices
public import ExactLow27Checks

@[expose] public section

namespace TwoColours.Cells.ExactLow27
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 27 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.ExactLow27
