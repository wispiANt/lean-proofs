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
def gram3 (M x0 x1 x2 : Mat d K) : ℝ :=
    (910) * form M x0 x0 +
    (-80) * form M x0 x1 +
    (512) * form M x0 x2 +
    (-80) * form M x1 x0 +
    (24) * form M x1 x1 +
    (-43) * form M x1 x2 +
    (512) * form M x2 x0 +
    (-43) * form M x2 x1 +
    (296) * form M x2 x2

lemma gram3_strict {M : Mat d K} (h : 0 ≤ M) (x0 x1 x2 : Mat d K) :
    Strict M (gram3 M x0 x1 x2) (M * x0 = 0 ∧ M * x1 = 0 ∧ M * x2 = 0) := by
  have hs := (combine (combine (weighted h (x0 + (-8/91 : ℝ) • x1 + (256/455 : ℝ) • x2) (r := 910) (by norm_num))
      (weighted h (x1 + (183/1544 : ℝ) • x2) (r := 1544/91) (by norm_num)))
      (weighted h (x2) (r := 59377/7720) (by norm_num)))
  refine Strict.transfer hs ?_ ?_
  · simp only [gram3, form, conjTranspose_add, conjTranspose_smul, star_trivial,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, tr_add, tr_smul]
    ring
  intro hh
  obtain ⟨⟨h0,h1⟩,h2⟩ := hh
  have e2 : M * x2 = 0 := by
    simpa only [Matrix.mul_add, mul_smul_comm, smul_zero, add_zero] using h2
  have e1 : M * x1 = 0 := by
    simpa only [Matrix.mul_add, mul_smul_comm, e2, smul_zero, add_zero] using h1
  have e0 : M * x0 = 0 := by
    simpa only [Matrix.mul_add, mul_smul_comm, e1, e2, smul_zero, add_zero] using h0
  exact ⟨e0,e1,e2⟩
