module

public import Alspach.B14Enum

@[expose] public section

namespace Alspach.B14.N14

set_option maxRecDepth 4096
set_option maxHeartbeats 0

theorem cover3 : ancestorGroup14 3 = [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]] := by
  apply beq_iff_eq.1
  decide +kernel

end Alspach.B14.N14
