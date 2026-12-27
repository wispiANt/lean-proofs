module

public import MidRank76Prices
public import MidRank76Checks

@[expose] public section

namespace TwoColours.Cells.MidRank76
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 76 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank76
