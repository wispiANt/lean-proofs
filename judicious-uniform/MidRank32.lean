module

public import MidRank32Prices
public import MidRank32Checks

@[expose] public section

namespace TwoColours.Cells.MidRank32
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 32 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank32
