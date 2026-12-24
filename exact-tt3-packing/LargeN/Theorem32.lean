module

public import LargeN.LP
public import LargeN.TwoLevel
public import LargeN.GoodPath
public import LargeN.Local
public import LargeN.Structure
public import LargeN.FracMain

@[expose] public section

/-! # Theorem 3.2 (fractional packings with small star deficits), without hypotheses -/

namespace LargeN

/-- Theorem 3.2. -/
theorem frac : FracStmt :=
  frac_of lp twoLevel goodPath (structure_of_local localStructure)

end LargeN
