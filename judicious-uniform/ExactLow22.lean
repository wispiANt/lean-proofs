module

public import ExactLow22Prices
public import ExactLow22Checks

@[expose] public section

namespace TwoColours.Cells.ExactLow22
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 22 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.ExactLow22
