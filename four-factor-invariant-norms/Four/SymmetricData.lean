module

public import Four.Reduced
public import Four.CertFinite

@[expose] public section

namespace UI4.Small.Cert.Fast
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

theorem sym4 : b4_42.basis.all (symmetric A4 [1,8,16]) = true := by decide +kernel
theorem sym5 : b5_42.basis.all (symmetric A5 [1,8]) = true := by decide +kernel
theorem sym6 : b6_84.basis.all (symmetric A6 [1,8]) = true := by decide +kernel
theorem sym7 : b7_42.basis.all (symmetric A7 [1,16]) = true := by decide +kernel

end UI4.Small.Cert.Fast
