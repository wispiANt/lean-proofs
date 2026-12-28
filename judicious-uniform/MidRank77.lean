module

public import MidRank77Prices
public import MidRank77Checks

@[expose] public section

namespace TwoColours.Cells.MidRank77
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 77 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank77
