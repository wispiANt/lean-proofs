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
def gram7 (M x0 x1 x2 x3 : Mat d K) : ℝ :=
    (200) * form M x0 x0 +
    (376) * form M x0 x1 +
    (-240) * form M x0 x2 +
    (-32) * form M x0 x3 +
    (376) * form M x1 x0 +
    (768) * form M x1 x1 +
    (-480) * form M x1 x2 +
    (-64) * form M x1 x3 +
    (-240) * form M x2 x0 +
    (-480) * form M x2 x1 +
    (320) * form M x2 x2 +
    (40) * form M x2 x3 +
    (-32) * form M x3 x0 +
    (-64) * form M x3 x1 +
    (40) * form M x3 x2 +
    (16) * form M x3 x3

lemma gram7_strict {M : Mat d K} (h : 0 ≤ M) (x0 x1 x2 x3 : Mat d K) :
    Strict M (gram7 M x0 x1 x2 x3) (M * x0 = 0 ∧ M * x1 = 0 ∧ M * x2 = 0 ∧ M * x3 = 0) := by
  have hs := (combine (combine (combine (weighted h (x0 + (47/25 : ℝ) • x1 + (-6/5 : ℝ) • x2 + (-4/25 : ℝ) • x3) (r := 200) (by norm_num))
      (weighted h (x1 + (-90/191 : ℝ) • x2 + (-12/191 : ℝ) • x3) (r := 1528/25) (by norm_num)))
      (weighted h (x2 + (-1/88 : ℝ) • x3) (r := 3520/191) (by norm_num)))
      (weighted h (x3) (r := 117/11) (by norm_num)))
  refine Strict.transfer hs ?_ ?_
  · simp only [gram7, form, conjTranspose_add, conjTranspose_smul, star_trivial,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, tr_add, tr_smul]
    ring
  intro hh
  obtain ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩ := hh
  have e3 : M * x3 = 0 := by
    simpa only [Matrix.mul_add, mul_smul_comm, smul_zero, add_zero] using h3
  have e2 : M * x2 = 0 := by
    simpa only [Matrix.mul_add, mul_smul_comm, e3, smul_zero, add_zero] using h2
  have e1 : M * x1 = 0 := by
    simpa only [Matrix.mul_add, mul_smul_comm, e2, e3, smul_zero, add_zero] using h1
  have e0 : M * x0 = 0 := by
    simpa only [Matrix.mul_add, mul_smul_comm, e1, e2, e3, smul_zero, add_zero] using h0
  exact ⟨e0,e1,e2,e3⟩
