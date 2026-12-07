module

public import Diamond6.LinkCertificate

@[expose] public section

namespace Diamond6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkBlock4 (mid : Fin 16) (lo : Fin 256) :
    maskCertificate (16384 + 256 * mid.val + lo.val) := by
  fin_cases mid <;> revert lo <;> decide +kernel

end Diamond6
