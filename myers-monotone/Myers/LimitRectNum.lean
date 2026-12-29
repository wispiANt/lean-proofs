module

public import Mathlib

@[expose] public section

/-! Exact evaluation of the continuum area at a rational radius. All
summands share a denominator, so only the final quotient is rational. -/
namespace Myers.K7.Limit.Rect
open Finset

def raw (s k : ℕ) (a b : ℤ) : ℤ :=
  ∑ i ∈ Icc s k, (k.choose i : ℤ) * a^i * b^(k-i)

def qArea (s t : ℕ) (r : ℚ) : ℚ :=
  let k := s+t
  (raw s k r.num (2*r.den-r.num) : ℚ) /
    (((k.choose s : ℕ) : ℚ) * (r.den : ℚ)^k)

def lowerU (o : Bool) (s : ℕ) (r : ℚ) := qArea s (s+o.toNat) r
def upperU (o : Bool) (s : ℕ) (r : ℚ) := qArea s (s+o.toNat) r

def mass (o : Bool) (s : ℕ) : ℚ :=
  2^(s+(s+o.toNat)) / ((s+(s+o.toNat)).choose s : ℚ)

def plus (o : Bool) (s : ℕ) (n r : ℚ) : ℚ :=
  max 0 (2-r+1/n) ^ (s+o.toNat)

def error (o : Bool) (s : ℕ) (n : ℚ) : ℚ :=
  (if o then mass o s*s*(s+1)*(2*s+1)/(6*n^2)
   else mass o s*s*(4*(s:ℚ)^2-1)/(12*n^2)) +
  if o then 0 else (s:ℚ)^2/(2*n^2)*(1+1/(2*n))^(2*s-2)

end Myers.K7.Limit.Rect
