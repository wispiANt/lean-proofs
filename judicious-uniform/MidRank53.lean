module

public import MidRank53Prices
public import MidRank53Checks

@[expose] public section

namespace TwoColours.Cells.MidRank53
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 53 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank53
