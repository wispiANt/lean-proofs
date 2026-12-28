module

public import MidRank39Prices
public import MidRank39Checks

@[expose] public section

namespace TwoColours.Cells.MidRank39
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 39 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank39
