module

public import MidRank64Prices
public import MidRank64Checks

@[expose] public section

namespace TwoColours.Cells.MidRank64
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 64 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank64
