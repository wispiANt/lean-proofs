module

public import Mathlib.Basic.Real.Basic

@[expose] public section
noncomputable section
namespace UI4

def weight (x e : ℝ) :=
  let k := max (1-x) 0
  let h := max (x-1) 0
  e * (20*x^4 + x*(78*k - 46*k^2 + 16*k^3) + 8*k^2) +
  (1-e) * (x*(20*h^3 + 55*h^2 + 60*h) + 8*(h^2+2*h))

end UI4
end
