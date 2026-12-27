module

public import MidRank86Prices
public import MidRank86Checks

@[expose] public section

namespace TwoColours.Cells.MidRank86
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 86 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank86
