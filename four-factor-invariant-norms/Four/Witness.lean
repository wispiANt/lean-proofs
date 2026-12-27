module

public import Four.CertFinite

@[expose] public section

namespace UI4.Small.Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

theorem enough4 : enough A4 bs4 := by decide +kernel
theorem enough5 : enough A5 bs5 := by decide +kernel
theorem enough6 : enough A6 bs6 := by decide +kernel
theorem enough7 : enough A7 bs7 := by decide +kernel

end UI4.Small.Cert
