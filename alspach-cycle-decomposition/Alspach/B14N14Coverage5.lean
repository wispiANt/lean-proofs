module

public import Alspach.B14Enum

@[expose] public section

namespace Alspach.B14.N14

set_option maxRecDepth 4096
set_option maxHeartbeats 0

theorem cover5 : ancestorGroup14 5 = [[5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 3], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4]] := by
  apply beq_iff_eq.1
  decide +kernel

end Alspach.B14.N14
