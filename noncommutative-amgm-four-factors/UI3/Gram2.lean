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
def gram2 (M x0 x1 x2 x3 : Mat d K) : ℝ :=
    (2368) * form M x0 x0 +
    (910) * form M x0 x1 +
    (-346) * form M x0 x2 +
    (-1482) * form M x0 x3 +
    (910) * form M x1 x0 +
    (910) * form M x1 x1 +
    (-24) * form M x1 x2 +
    (-336) * form M x1 x3 +
    (-346) * form M x2 x0 +
    (-24) * form M x2 x1 +
    (84) * form M x2 x2 +
    (259) * form M x2 x3 +
    (-1482) * form M x3 x0 +
    (-336) * form M x3 x1 +
    (259) * form M x3 x2 +
    (1056) * form M x3 x3

lemma gram2_strict {M : Mat d K} (h : 0 ≤ M) (x0 x1 x2 x3 : Mat d K) :
    Strict M (gram2 M x0 x1 x2 x3) (M * x0 = 0 ∧ M * x1 = 0 ∧ M * x2 = 0 ∧ M * x3 = 0) := by
  have hs := (combine (combine (combine (weighted h (x0 + (455/1184 : ℝ) • x1 + (-173/1184 : ℝ) • x2 + (-741/1184 : ℝ) • x3) (r := 2368) (by norm_num))
      (weighted h (x1 + (64507/331695 : ℝ) • x2 + (6583/15795 : ℝ) • x3) (r := 331695/592) (by norm_num)))
      (weighted h (x2 + (-980553/4064318 : ℝ) • x3) (r := 4064318/331695) (by norm_num)))
      (weighted h (x3) (r := 123798405/4064318) (by norm_num)))
  refine Strict.transfer hs ?_ ?_
  · simp only [gram2, form, conjTranspose_add, conjTranspose_smul, star_trivial,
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
