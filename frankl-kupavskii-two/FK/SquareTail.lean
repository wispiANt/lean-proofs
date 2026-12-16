module

public import FK.SquareParams
public import FK.SquareBi
import all Mathlib.Basic.Real.Basic

@[expose] public section

namespace FK.Cert.Tail

open FK.Cert.Bi

noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

structure Row where
  x : E
  b : E
  j : E
  ℓ : E
  τ : E
  u : E
  C : E

def row4 : Row := ⟨229/1000,68/1000,343/1000,-8/1000,2301/1000,370/1000,-253/1000⟩

def a (k : E) := (5*k+1)/(3*(3*k+1))
def ρ (k : E) := k/(2*k+1)
def d (k : E) := (k-1)/(2*k)
def t (k : E) := d k * (k-2)/(2*k-1)
def v (_k a : E) := a * (1-a)
def c (k a : E) := 1 - a / ρ k

def κ (k : E) :=
  short (k*(2*k+1)/((3*k+1)*(3*k)))
    ((2*k+1)/(3*(3*k+1)))
def p₁ (k : E) := k/(3*k+1)
def p₂ (k : E) := p₁ k * (k-1)/(3*k)
def p₃ (k : E) := p₂ k * (k-2)/(3*k-1)
def p₄ (k : E) := p₃ k * (k-3)/(3*k-2)
def H3 (k : E) :=
  short ((p₁ k - 3*p₂ k + 2*p₃ k)/κ k)
    ((k+1)/(3*k-1))
def H4 (k : E) :=
  short ((p₁ k - 7*p₂ k + 12*p₃ k - 6*p₄ k)/κ k)
    (-(3*k*k-3*k-2)/((3*k-2)*(3*k-1)))
def H22 (k : E) :=
  short (3*(p₂ k - 2*p₃ k + p₄ k)/(sq (κ k)))
    (18*k*(k-1)*(3*k+1)/((2*k+1)*(3*k-2)*(3*k-1)))

def mLo (k a : E) := (2*ρ k*a - (sq a)*(2-ρ k))/(ρ k*(2+a))
def mHi (k a : E) := a + (1-3*a)/(3*ρ k)
def wLo (k a m : E) := (m - a*c k a - t k*v k a)/(1-t k)
def wHi (k a m : E) := (m - a*c k a + d k*v k a)/(1+d k)
def B1 (k a m : E) :=
  (3*k)/((3*k+1)*ρ k)*(ρ k*(2+a)*m + (sq (a))*(2-ρ k) - 2*ρ k*a)
def q (r : Row) (_k : E) := -2*r.x/(1+(sq (r.x)))
def σ (r : Row) (_k : E) := (1-(sq (r.x)))/(1+(sq (r.x)))
def D (r : Row) (k : E) := (sq (r.j))/(2*r.b) - d k
def R (r : Row) (k : E) := (1-q r k)*(r.ℓ+2*r.b*r.τ)+σ r k*r.j
def h (r : Row) (k : E) := (r.C - (1-q r k)*(r.u-r.b*(sq (r.τ))) - q r k*D r k)/σ r k
def P3 (r : Row) (k : E) := 18*r.b*(1+d k+3*r.ℓ)*H3 k
def P4 (r : Row) (k : E) := 81*(sq (r.b))*H4 k

def param (r : Row) (z : ℝ × ℝ) : Params :=
  ⟨r.x.val z, r.b.val z, r.j.val z, r.ℓ.val z, r.τ.val z, r.u.val z, r.C.val z⟩


def K : E := 20+var
def A : E := a K - varY/(80000*(1+varY))
def cap : E := 2*K/(3*K+1)-1639/10000

/-- N and T give the numerator and denominator of A. This lets us
write all six endpoints with small degrees in both variables. Each
replacement below carries an equality check in `Bi.short`. -/
def N : E := (5*K+1)*80000*(1+varY)-3*(3*K+1)*varY
def T : E := 3*(3*K+1)*80000*(1+varY)

def L : E := short (mLo K A) (N*(2*K*T-3*N*K-2*N)/(K*T*(N+2*T)))
def U : E := short (mHi K A) ((2*K*T+T-3*N*K-3*N)/(3*K*T))
def LL : E := short (wLo K A L)
  (N*(9*N*N*K*K-3*N*N*K+N*T*K*K-3*N*T*K+2*N*T-2*T*T*K*K+6*T*T*K-4*T*T) /
    (T*T*(N+2*T)*(K+1)*(3*K-2)))
def LH : E := short (wHi K A L)
  (N*(3*N*N*K+3*N*N-N*T*K+N*T+2*T*T*K-2*T*T)/(T*T*(N+2*T)*(3*K-1)))
def HL : E := short (wLo K A U)
  ((27*N*N*K*K-9*N*N*K-27*N*T*K*K+9*N*T*K+8*T*T*K*K-2*T*T)/(3*T*T*(K+1)*(3*K-2)))
def HH : E := short (wHi K A U)
  ((9*N*N*K+9*N*N-9*N*T*K-9*N*T+4*T*T*K+2*T*T)/(3*T*T*(3*K-1)))
end
end FK.Cert.Tail
