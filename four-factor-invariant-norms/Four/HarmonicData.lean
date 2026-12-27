module

public import Four.Symmetry3
public import Four.CertData6
public import Four.CertAutos

@[expose] public section
namespace UI4.Small.Cert.Fast
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
theorem harmonic88 : b6_88.basis.all (Harmonic.check A6 [1,1,1,1,1,1]) = true := by decide +kernel
theorem harmonic89 : b6_89.basis.all (Harmonic.check A6 [1,-1,1,-1,1,-1]) = true := by decide +kernel
theorem harmonic90 : b6_90.basis.all (Harmonic.check A6 [2,-1,-1,2,-1,-1]) = true := by decide +kernel
theorem harmonic91 : b6_91.basis.all (Harmonic.check A6 [2,1,-1,-2,-1,1]) = true := by decide +kernel
end UI4.Small.Cert.Fast
