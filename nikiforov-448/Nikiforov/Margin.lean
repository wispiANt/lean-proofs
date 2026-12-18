module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Nikiforov.Certificate

def margin (b d c h m q u : ℝ) : ℝ :=
  let C := b+d*c
  let W := 1+2*m+h
  let V := q*((1-q)*m+q*h)
  let M := C-2*m*(b+d-2*m)-h
  C+(W-C)*u-C*V-W*(q*d*(1-c)+(1-q)*d*c)-
    (61/100+q/10)*(W*(1+q*(M-1)/2)+q*h*h/2)

def size (high : Bool) (s : ℝ) := if high then 1/2+7/20*s else s/2

def slope (low high : Bool) (m q : ℝ) :=
  if low then (if high then 1+q*(2*m-1)/2 else 2*m) else (1+q)*(1-q+q*m)

def box (low high : Bool) (s q b d c f : ℝ) :=
  let m := size high s
  margin (1+b/2) (d/5) ((1+c)/2) (f*m^2) m q (slope low high m q)

def Good (low high : Bool) (s q b d c f : ℝ) :=
  0 < box low high s q b d c f

end Nikiforov.Certificate
