module

public import Four.Symmetry2
public import Four.CertAutos
public import Four.CertData4
public import Four.CertData5
public import Four.CertData6
public import Four.CertData7

@[expose] public section

namespace UI4.Small.Cert.Fast
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

theorem good2_4 : good2 A4 b4_43 = true := by decide +kernel
theorem good2_5 : good2 A5 b5_43 = true := by decide +kernel
theorem good2_6 : good2 A6 b6_85 = true := by decide +kernel
theorem good2_7 : good2 A7 b7_43 = true := by decide +kernel

end UI4.Small.Cert.Fast
