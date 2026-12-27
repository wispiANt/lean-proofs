module

public import MidRank82Prices
public import MidRank82Checks

@[expose] public section

namespace TwoColours.Cells.MidRank82
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384

theorem weighted : Weighted 82 :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked le_rfl le_rfl

end TwoColours.Cells.MidRank82
