module

public import DebSokal.Reversed.Tables.Mixed
public import DebSokal.Certificate.States

/-!
# Checking the reversal table for `(a - 1) * t`

Kernel computation compares the four successors of every state of total index at most six
in tab11 with the actions on its signed form. The support bound handles all indices
outside this simplex.
-/

@[expose] public section

namespace DebSokal.Four
set_option maxHeartbeats 100000000
set_option maxRecDepth 16000
theorem go11 : simplex (okStep tab11) = true := by decide +kernel
end DebSokal.Four
