module

public import ExactLow9Prices
public import ExactLow9Checks

@[expose] public section

namespace TwoColours.Cells.ExactLow9
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 9 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.ExactLow9
