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
def gram8 (M x0 x1 x2 x3 x4 x5 : Mat d K) : ℝ :=
    (1632) * form M x0 x0 +
    (-816) * form M x0 x1 +
    (-632) * form M x0 x2 +
    (-910) * form M x0 x3 +
    (328) * form M x0 x4 +
    (-824) * form M x0 x5 +
    (-816) * form M x1 x0 +
    (4000) * form M x1 x1 +
    (3696) * form M x1 x2 +
    (768) * form M x1 x3 +
    (16) * form M x1 x4 +
    (360) * form M x1 x5 +
    (-632) * form M x2 x0 +
    (3696) * form M x2 x1 +
    (4752) * form M x2 x2 +
    (168) * form M x2 x3 +
    (256) * form M x2 x4 +
    (192) * form M x2 x5 +
    (-910) * form M x3 x0 +
    (768) * form M x3 x1 +
    (168) * form M x3 x2 +
    (910) * form M x3 x3 +
    (-152) * form M x3 x4 +
    (448) * form M x3 x5 +
    (328) * form M x4 x0 +
    (16) * form M x4 x1 +
    (256) * form M x4 x2 +
    (-152) * form M x4 x3 +
    (176) * form M x4 x4 +
    (-200) * form M x4 x5 +
    (-824) * form M x5 x0 +
    (360) * form M x5 x1 +
    (192) * form M x5 x2 +
    (448) * form M x5 x3 +
    (-200) * form M x5 x4 +
    (448) * form M x5 x5

lemma gram8_strict {M : Mat d K} (h : 0 ≤ M) (x0 x1 x2 x3 x4 x5 : Mat d K) :
    Strict M (gram8 M x0 x1 x2 x3 x4 x5) (M * x0 = 0 ∧ M * x1 = 0 ∧ M * x2 = 0 ∧ M * x3 = 0 ∧ M * x4 = 0 ∧ M * x5 = 0) := by
  have hs := (combine (combine (combine (combine (combine (weighted h (x0 + (-1/2 : ℝ) • x1 + (-79/204 : ℝ) • x2 + (-455/816 : ℝ) • x3 + (41/204 : ℝ) • x4 + (-103/204 : ℝ) • x5) (r := 1632) (by norm_num))
      (weighted h (x1 + (845/898 : ℝ) • x2 + (313/3592 : ℝ) • x3 + (45/898 : ℝ) • x4 + (-13/898 : ℝ) • x5) (r := 3592) (by norm_num)))
      (weighted h (x2 + (-2741747/7595270 : ℝ) • x3 + (611527/3797635 : ℝ) • x4 + (-447487/7595270 : ℝ) • x5) (r := 30381080/22899) (by norm_num)))
      (weighted h (x3 + (53943016/118268567 : ℝ) • x4 + (-266946574/1537491371 : ℝ) • x5) (r := 1537491371/7595270) (by norm_num)))
      (weighted h (x4 + (-23422717/181425566 : ℝ) • x5) (r := 2902809056/118268567) (by norm_num)))
      (weighted h (x5) (r := 23692966868/1179266179) (by norm_num)))
  refine Strict.transfer hs ?_ ?_
  · simp only [gram8, form, conjTranspose_add, conjTranspose_smul, star_trivial,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, tr_add, tr_smul]
    ring
  intro hh
  obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩ := hh
  have e5 : M * x5 = 0 := by
    simpa only [Matrix.mul_add, mul_smul_comm, smul_zero, add_zero] using h5
  have e4 : M * x4 = 0 := by
    simpa only [Matrix.mul_add, mul_smul_comm, e5, smul_zero, add_zero] using h4
  have e3 : M * x3 = 0 := by
    simpa only [Matrix.mul_add, mul_smul_comm, e4, e5, smul_zero, add_zero] using h3
  have e2 : M * x2 = 0 := by
    simpa only [Matrix.mul_add, mul_smul_comm, e3, e4, e5, smul_zero, add_zero] using h2
  have e1 : M * x1 = 0 := by
    simpa only [Matrix.mul_add, mul_smul_comm, e2, e3, e4, e5, smul_zero, add_zero] using h1
  have e0 : M * x0 = 0 := by
    simpa only [Matrix.mul_add, mul_smul_comm, e1, e2, e3, e4, e5, smul_zero, add_zero] using h0
  exact ⟨e0,e1,e2,e3,e4,e5⟩
