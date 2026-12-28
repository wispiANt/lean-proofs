module

public import MidRank48Prices
public import MidRank48Checks

@[expose] public section

namespace TwoColours.Cells.MidRank48
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 48 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank48
