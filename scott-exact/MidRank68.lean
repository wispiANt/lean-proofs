module

public import MidRank68Prices
public import MidRank68Checks

@[expose] public section

namespace TwoColours.Cells.MidRank68
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 68 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank68
