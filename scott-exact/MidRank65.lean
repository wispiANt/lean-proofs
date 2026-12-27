module

public import MidRank65Prices
public import MidRank65Checks

@[expose] public section

namespace TwoColours.Cells.MidRank65
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 65 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank65
