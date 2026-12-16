module
public import UI3.Base

@[expose] public section
open Matrix Zhang Recht.Two
open scoped MatrixOrder ComplexOrder
namespace Recht.Three
noncomputable section
set_option maxHeartbeats 20000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
variable {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
def gram1 (M x0 : Mat d K) : ℝ :=
    (90) * form M x0 x0

lemma gram1_strict {M : Mat d K} (h : 0 ≤ M) (x0 : Mat d K) :
    Strict M (gram1 M x0) (M * x0 = 0) := by
  have hs := (weighted h (x0) (r := 90) (by norm_num))
  exact hs
