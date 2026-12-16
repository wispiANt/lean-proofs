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
def gram4 (M x0 x1 x2 x3 x4 x5 : Mat d K) : ℝ :=
    (4000) * form M x0 x0 +
    (-2000) * form M x0 x1 +
    (-474) * form M x0 x2 +
    (-294) * form M x0 x3 +
    (136) * form M x0 x4 +
    (-388) * form M x0 x5 +
    (-2000) * form M x1 x0 +
    (8000) * form M x1 x1 +
    (2000) * form M x1 x2 +
    (-1128) * form M x1 x3 +
    (-136) * form M x1 x4 +
    (-64) * form M x1 x5 +
    (-474) * form M x2 x0 +
    (2000) * form M x2 x1 +
    (526) * form M x2 x2 +
    (-208) * form M x2 x3 +
    (-64) * form M x2 x4 +
    (-56) * form M x2 x5 +
    (-294) * form M x3 x0 +
    (-1128) * form M x3 x1 +
    (-208) * form M x3 x2 +
    (848) * form M x3 x3 +
    (-130) * form M x3 x4 +
    (-232) * form M x3 x5 +
    (136) * form M x4 x0 +
    (-136) * form M x4 x1 +
    (-64) * form M x4 x2 +
    (-130) * form M x4 x3 +
    (328) * form M x4 x4 +
    (-50) * form M x4 x5 +
    (-388) * form M x5 x0 +
    (-64) * form M x5 x1 +
    (-56) * form M x5 x2 +
    (-232) * form M x5 x3 +
    (-50) * form M x5 x4 +
    (272) * form M x5 x5

lemma gram4_strict {M : Mat d K} (h : 0 ≤ M) (x0 x1 x2 x3 x4 x5 : Mat d K) :
    Strict M (gram4 M x0 x1 x2 x3 x4 x5) (M * x0 = 0 ∧ M * x1 = 0 ∧ M * x2 = 0 ∧ M * x3 = 0 ∧ M * x4 = 0 ∧ M * x5 = 0) := by
  have hs := (combine (combine (combine (combine (combine (weighted h (x0 + (-1/2 : ℝ) • x1 + (-237/2000 : ℝ) • x2 + (-147/2000 : ℝ) • x3 + (17/500 : ℝ) • x4 + (-97/1000 : ℝ) • x5) (r := 4000) (by norm_num))
      (weighted h (x1 + (1763/7000 : ℝ) • x2 + (-51/280 : ℝ) • x3 + (-17/1750 : ℝ) • x4 + (-129/3500 : ℝ) • x5) (r := 7000) (by norm_num)))
      (weighted h (x2 + (68494/22581 : ℝ) • x3 + (-8971/7527 : ℝ) • x4 + (-32374/22581 : ℝ) • x5) (r := 22581/875) (by norm_num)))
      (weighted h (x3 + (-110346657/1006883639 : ℝ) • x4 + (-551212868/1006883639 : ℝ) • x5) (r := 1006883639/2822625) (by norm_num)))
      (weighted h (x4 + (-52767093629/141856166795 : ℝ) • x5) (r := 283712333590/1006883639) (by norm_num)))
      (weighted h (x5) (r := 3676257465322/141856166795) (by norm_num)))
  refine Strict.transfer hs ?_ ?_
  · simp only [gram4, form, conjTranspose_add, conjTranspose_smul, star_trivial,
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
