module

public import LargeN.Completion
public import RequestProject.TypedTriangle.MainPaperIII

@[expose] public section

/-! # Theorem T for the pattern `cdrF`, from Traverso Gianini's package -/

namespace LargeN

/-- Theorem T with `α = 1/32`, `C = 4`, `h = 6`. -/
theorem theoremT : TheoremT :=
  TypedTriangle.Vortex.main_theorem_T CDRBicolour.Absorption.cdrF (1 / 32) 4 6
    (by norm_num) (by norm_num) le_rfl

end LargeN
