module

public import MidRank61Prices
public import MidRank61Checks

@[expose] public section

namespace TwoColours.Cells.MidRank61
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 61 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank61
