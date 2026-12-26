module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FunProp

@[expose] public section

namespace KKT

noncomputable def P (r : ℕ) (x : ℝ) := ∑ i ∈ Finset.range r, x ^ i

noncomputable def h (r : ℕ) (g u : ℝ) :=
  if g ^ r = 1 then 1 / (r : ℝ) - 1 / P r (g * Real.exp u)
  else Real.log ((P r (g * Real.exp u) - (1 - g ^ r)) / (g * P r (g * Real.exp u))) / (1 - g ^ r)

end KKT
