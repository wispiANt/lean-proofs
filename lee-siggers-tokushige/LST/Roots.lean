module

public import LST.Survival
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace LST
theorem radicals_exist : Nonempty Radicals :=
  ⟨⟨Real.sqrt,Real.sqrt_nonneg,fun {_} h => Real.sq_sqrt h⟩⟩
end LST
