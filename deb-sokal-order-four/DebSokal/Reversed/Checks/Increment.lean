module

public import DebSokal.Reversed.Tables.Increment
public import DebSokal.Certificate.States

/-!
# Checking the reversal table for `t`

Kernel computation compares the four successors of every state of total index at most six
in tab01 with the actions on its signed form. The support bound handles all indices
outside this simplex.
-/

@[expose] public section

namespace DebSokal.Four
set_option maxHeartbeats 100000000
set_option maxRecDepth 16000
theorem go01 : simplex (okStep tab01) = true := by decide +kernel
end DebSokal.Four
