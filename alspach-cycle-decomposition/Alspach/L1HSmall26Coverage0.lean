module

public import Alspach.L1HSmall26Data

@[expose] public section

namespace Alspach.L1H

open Alspach.Small

theorem fin26_row0 :
    ((List.range 13).all fun b =>
      (none :: (List.range' 6 20).map some).all fun ko =>
        !(decide (IsAncestor 26 (canonL 26 0 b (cOf 26 0 b ko) ko)) &&
          decide (3 ≤ cOf 26 0 b ko) && decide (26 = 24 → 2 ≤ b)) ||
        decide (canonL 26 0 b (cOf 26 0 b ko) ko ∈ cands26)) = true := by
  decide +kernel

end Alspach.L1H
