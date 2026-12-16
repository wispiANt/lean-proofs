module

public import EMC.CertificateDefs

@[expose] public section

namespace FK.Cert
open EMC.Cert

noncomputable section

def v (_k a : ℝ) := a * (1-a)
def c (k a : ℝ) := 1 - a / ρ k

def mLo (k a : ℝ) := (2*ρ k*a - (a)^2*(2-ρ k))/(ρ k*(2+a))
def mHi (k a : ℝ) := a + (1-3*a)/(3*ρ k)
def wLo (k a m : ℝ) := (m - a*c k a - t k*v k a)/(1-t k)
def wHi (k a m : ℝ) := (m - a*c k a + d k*v k a)/(1+d k)
def B1 (k a m : ℝ) :=
  (3*k)/((3*k+1)*ρ k)*(ρ k*(2+a)*m + (a)^2*(2-ρ k) - 2*ρ k*a)
def B2 (k a m w : ℝ) :=
  (c k a)^2 + (t k-d k)*(m-a*c k a) + d k*t k*v k a + (1-d k*t k-t k+d k)*w

end
end FK.Cert
