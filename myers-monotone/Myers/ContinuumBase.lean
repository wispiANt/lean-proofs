module

public import Myers.LimitRatio
public import Myers.ScalarSteps

@[expose] public section

noncomputable section

/-! Real comparison kernel for the continuum comparison. We allow distinct exponents
s,t so that the dual estimate is an instance of the same upper bound. -/
namespace Myers.K7.Limit
open Finset

def rt (s : ℕ) (x : ℝ) := x ^ (s:ℝ)⁻¹

def total (s t : ℕ) : ℝ := (2:ℝ)^(s+t) / ((s+t).choose s : ℝ)
def D0 (o : Bool) (s : ℕ) : ℝ := total s (s+o.toNat)

def betaArea (s t : ℕ) (r : ℝ) : ℝ :=
  total s t * ∑ i ∈ Icc s (s+t),
    ((s+t).choose i : ℝ) * (r/2)^i * (1-r/2)^(s+t-i)

def area (s t : ℕ) (x : ℝ) := betaArea s t (min 2 (rt s x))
def grad (s t : ℕ) (x : ℝ) := max 0 (2-rt s x) ^ t

variable (o : Bool) (s : ℕ)

def U0 (x : ℝ) := area s (s+o.toNat) x
def ell0 (x : ℝ) := grad s (s+o.toNat) x
def ellPlus (n x : ℝ) := max 0 (2-rt s x + 1/n) ^ (s+o.toNat)

def insideZ (x y : ℝ) :=
  if o then x*y*(2*(s+1)-s*(rt s x+rt s y)) else x*y

def A0 (x y : ℝ) := if rt s x + rt s y ≤ 2 then
  U0 o s x - insideZ o s x y else D0 o s - U0 o s y

def sigma0 (x y : ℝ) := if rt s x + rt s y ≤ 2 then
  (if o then x*((s+1)*(2-rt s y)-s*rt s x) else x) else ell0 o s y

def delta1 (n : ℝ) :=
  if o then D0 o s*s*(s+1)*(2*s+1)/(6*n^2)
  else D0 o s*s*(4*(s:ℝ)^2-1)/(12*n^2)

def delta (n : ℝ) := delta1 o s n +
  if o then 0 else (s:ℝ)^2/(2*n^2)*(1+1/(2*n))^(2*s-2)

end Myers.K7.Limit
end
