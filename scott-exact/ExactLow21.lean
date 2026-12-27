module

public import ExactLow21Prices
public import ExactLow21Checks

@[expose] public section

namespace TwoColours.Cells.ExactLow21
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 21 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.ExactLow21
