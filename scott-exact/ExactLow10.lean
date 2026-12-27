module

public import ExactLow10Prices
public import ExactLow10Checks

@[expose] public section

namespace TwoColours.Cells.ExactLow10
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 10 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.ExactLow10
