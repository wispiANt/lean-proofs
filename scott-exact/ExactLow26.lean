module

public import ExactLow26Prices
public import ExactLow26Checks

@[expose] public section

namespace TwoColours.Cells.ExactLow26
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 26 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.ExactLow26
