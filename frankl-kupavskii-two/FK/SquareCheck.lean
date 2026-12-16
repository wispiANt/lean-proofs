module

public import FK.SquareParams
public import EMC.CertificatePoly
import all Mathlib.Basic.Real.Basic

@[expose] public section

namespace FK.Cert.Check

open EMC.Cert.Poly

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
def cut (k a y : E) := mLo k a + (mHi k a - mLo k a)*y/100
def wLo (k a m : E) := (m - a*c k a - t k*v k a)/(1-t k)
def wHi (k a m : E) := (m - a*c k a + d k*v k a)/(1+d k)
def B2 (k a m w : E) :=
  (sq (c k a)) + (t k-d k)*(m-a*c k a) + d k*t k*v k a + (1-d k*t k-t k+d k)*w


def q (r : Row) (_k : E) := -2*r.x/(1+(sq (r.x)))
def σ (r : Row) (_k : E) := (1-(sq (r.x)))/(1+(sq (r.x)))
def D (r : Row) (k : E) := (sq (r.j))/(2*r.b) - d k
def R (r : Row) (k : E) := (1-q r k)*(r.ℓ+2*r.b*r.τ)+σ r k*r.j
def h (r : Row) (k : E) := (r.C - (1-q r k)*(r.u-r.b*(sq (r.τ))) - q r k*D r k)/σ r k
def P3 (r : Row) (k : E) := 18*r.b*(1+d k+3*r.ℓ)*H3 k
def P4 (r : Row) (k : E) := 81*(sq (r.b))*H4 k

def F (r : Row) (k a M m w : E) :=
  B2 k a m w + 2*r.u*c k a + (sq (r.u)) + a*((sq (D r k))+(sq (h r k))-2*D r k*r.u)
    - 2*r.C*m - 6*R r k*d k*w + 9*(sq (r.ℓ))*w + 6*(1-D r k)*r.ℓ*w + 6*r.j*h r k*w
    + 18*r.b*(c k a+d k*a+r.u)*w + 81*(sq (r.b))*H22 k*(sq w) + (P3 r k*M+P4 r k*(sq (M)))*w


def verify (r : Row) (k a M l u : E) :=
  lt (H4 k) (0) &&
  lt (0) (H22 k) &&
  lt (0) (r.b) &&
  lt (q r k) (1) &&
  lt (0) (σ r k) &&
  lt (0) (R r k) &&
  lt (0) (P3 r k + 2*P4 r k*M) &&
  lt (F r k a M l (wLo k a l)) (0) &&
  lt (F r k a M l (wHi k a l)) (0) &&
  lt (F r k a M u (wLo k a u)) (0) &&
  lt (F r k a M u (wHi k a u)) (0)


def param (r : Row) (z : ℝ) : Params :=
  ⟨r.x.val z, r.b.val z, r.j.val z, r.ℓ.val z, r.τ.val z, r.u.val z, r.C.val z⟩

theorem verify_sound {r : Row} {k a M l u : E} {z : ℝ} (hz : 0 ≤ z)
    (hv : verify r k a M l u) :
    Signs (param r z) (k.val z) (a.val z) (M.val z) (l.val z) (u.val z) := by
  simp only [verify, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,ha⟩,hb⟩,hc⟩,hd⟩ := hv
  constructor
  · exact lt_sound h₁ hz
  · exact lt_sound h₂ hz
  · exact lt_sound h₃ hz
  · exact lt_sound h₄ hz
  · exact lt_sound h₅ hz
  · exact lt_sound h₆ hz
  · exact lt_sound h₇ hz
  · exact lt_sound ha hz
  · exact lt_sound hb hz
  · exact lt_sound hc hz
  · exact lt_sound hd hz

end
end FK.Cert.Check
