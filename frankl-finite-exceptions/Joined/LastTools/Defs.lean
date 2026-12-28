module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

@[expose] public section

/-!
# Three constants and functions used in the statements

This file defines momC, phi and atomC.
-/

namespace LastTools

/-- The constant of the moment bounds. -/
noncomputable def momC (s : ℝ) : ℝ := (2 + ((2 * ⌈s⌉₊).factorial : ℝ)) * Real.exp 4

/-- The standard normal density. -/
noncomputable def phi (x : ℝ) : ℝ := Real.exp (-x ^ 2 / 2) / √(2 * Real.pi)

/-- The constant of Lemma 22 (b). -/
noncomputable def atomC (A : ℝ) : ℝ := 3 / 20 * Real.exp (-(2 * (A + 1) ^ 2 + 1))

end LastTools
