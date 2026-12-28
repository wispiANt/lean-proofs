module

public import ExactLow20Prices
public import ExactLow20Checks

@[expose] public section

namespace TwoColours.Cells.ExactLow20
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 20 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.ExactLow20
