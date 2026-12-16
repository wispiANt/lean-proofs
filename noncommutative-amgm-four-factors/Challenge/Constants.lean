module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Numerical constants of `Challenge.lean`, in their own module (see there). -/

namespace Zhang
noncomputable section

/-- `k = 4/27`. -/
def k : ℝ := 4/27
/-- `γ = 16/43`. -/
def γ : ℝ := 16/43
/-- `δ = 88/1849`. -/
def δ : ℝ := 88/1849

end
end Zhang

namespace Recht
noncomputable section

/-- `rate n = (n-1)(n-2)(n-3)/n³ = n(n-1)(n-2)(n-3)/n⁴`. -/
def rate (n : ℕ) : ℝ := ((n:ℝ)-1)*(n-2 : ℝ)*(n-3 : ℝ)/(n:ℝ)^3

end
end Recht
