module

public import FK.SquareDefs
@[expose] public section

namespace FK.Cert
open EMC.Cert (d H3 H4 H22)
noncomputable section

structure Params where
  x : ℝ
  b : ℝ
  j : ℝ
  ℓ : ℝ
  τ : ℝ
  u : ℝ
  C : ℝ

def q (p : Params) (_k : ℝ) := -2*p.x/(1+(p.x)^2)
def σ (p : Params) (_k : ℝ) := (1-(p.x)^2)/(1+(p.x)^2)
def D (p : Params) (k : ℝ) := (p.j)^2/(2*p.b) - d k
def R (p : Params) (k : ℝ) := (1-q p k)*(p.ℓ+2*p.b*p.τ)+σ p k*p.j
def h (p : Params) (k : ℝ) := (p.C - (1-q p k)*(p.u-p.b*(p.τ)^2) - q p k*D p k)/σ p k
def P3 (p : Params) (k : ℝ) := 18*p.b*(1+d k+3*p.ℓ)*H3 k
def P4 (p : Params) (k : ℝ) := 81*(p.b)^2*H4 k

def F (p : Params) (k a M m w : ℝ) :=
  B2 k a m w + 2*p.u*c k a + (p.u)^2 + a*((D p k)^2+(h p k)^2-2*D p k*p.u)
    - 2*p.C*m - 6*R p k*d k*w + 9*(p.ℓ)^2*w + 6*(1-D p k)*p.ℓ*w + 6*p.j*h p k*w
    + 18*p.b*(c k a+d k*a+p.u)*w + 81*(p.b)^2*H22 k*w^2 + (P3 p k*M+P4 p k*(M)^2)*w

structure Signs (p : Params) (k a M lo hi : ℝ) : Prop where
  H4_neg : H4 k < 0
  H22_pos : 0 < H22 k
  b_pos : 0 < p.b
  q_lt : q p k < 1
  σ_pos : 0 < σ p k
  R_pos : 0 < R p k
  slope : 0 < P3 p k + 2*P4 p k*M
  cornerLL : F p k a M (lo) (wLo k a (lo)) < 0
  cornerLH : F p k a M (lo) (wHi k a (lo)) < 0
  cornerHL : F p k a M (hi) (wLo k a (hi)) < 0
  cornerHH : F p k a M (hi) (wHi k a (hi)) < 0

end

end FK.Cert
