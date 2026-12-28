module

public import ExactLow24Prices
public import ExactLow24Checks

@[expose] public section

namespace TwoColours.Cells.ExactLow24
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 24 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.ExactLow24
