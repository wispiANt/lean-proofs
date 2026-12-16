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
def gram6 (M x0 x1 x2 x3 x4 x5 x6 x7 x8 : Mat d K) : ℝ :=
    (8000) * form M x0 x0 +
    (-2000) * form M x0 x1 +
    (2792) * form M x0 x2 +
    (-7120) * form M x0 x3 +
    (-4848) * form M x0 x4 +
    (-3200) * form M x0 x5 +
    (914) * form M x0 x6 +
    (-228) * form M x0 x7 +
    (-404) * form M x0 x8 +
    (-2000) * form M x1 x0 +
    (8000) * form M x1 x1 +
    (-4312) * form M x1 x2 +
    (3696) * form M x1 x3 +
    (2376) * form M x1 x4 +
    (-2000) * form M x1 x5 +
    (1992) * form M x1 x6 +
    (-648) * form M x1 x7 +
    (44) * form M x1 x8 +
    (2792) * form M x2 x0 +
    (-4312) * form M x2 x1 +
    (6896) * form M x2 x2 +
    (-5144) * form M x2 x3 +
    (-3008) * form M x2 x4 +
    (2344) * form M x2 x5 +
    (-3422) * form M x2 x6 +
    (1024) * form M x2 x7 +
    (-504) * form M x2 x8 +
    (-7120) * form M x3 x0 +
    (3696) * form M x3 x1 +
    (-5144) * form M x3 x2 +
    (11392) * form M x3 x3 +
    (6072) * form M x3 x4 +
    (-288) * form M x3 x5 +
    (1008) * form M x3 x6 +
    (-344) * form M x3 x7 +
    (40) * form M x3 x8 +
    (-4848) * form M x4 x0 +
    (2376) * form M x4 x1 +
    (-3008) * form M x4 x2 +
    (6072) * form M x4 x3 +
    (4752) * form M x4 x4 +
    (236) * form M x4 x5 +
    (-744) * form M x4 x6 +
    (176) * form M x4 x7 +
    (200) * form M x4 x8 +
    (-3200) * form M x5 x0 +
    (-2000) * form M x5 x1 +
    (2344) * form M x5 x2 +
    (-288) * form M x5 x3 +
    (236) * form M x5 x4 +
    (4200) * form M x5 x5 +
    (-2224) * form M x5 x6 +
    (664) * form M x5 x7 +
    (180) * form M x5 x8 +
    (914) * form M x6 x0 +
    (1992) * form M x6 x1 +
    (-3422) * form M x6 x2 +
    (1008) * form M x6 x3 +
    (-744) * form M x6 x4 +
    (-2224) * form M x6 x5 +
    (3664) * form M x6 x6 +
    (-1182) * form M x6 x7 +
    (-104) * form M x6 x8 +
    (-228) * form M x7 x0 +
    (-648) * form M x7 x1 +
    (1024) * form M x7 x2 +
    (-344) * form M x7 x3 +
    (176) * form M x7 x4 +
    (664) * form M x7 x5 +
    (-1182) * form M x7 x6 +
    (464) * form M x7 x7 +
    (184) * form M x7 x8 +
    (-404) * form M x8 x0 +
    (44) * form M x8 x1 +
    (-504) * form M x8 x2 +
    (40) * form M x8 x3 +
    (200) * form M x8 x4 +
    (180) * form M x8 x5 +
    (-104) * form M x8 x6 +
    (184) * form M x8 x7 +
    (440) * form M x8 x8

lemma gram6_strict {M : Mat d K} (h : 0 ≤ M) (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Mat d K) :
    Strict M (gram6 M x0 x1 x2 x3 x4 x5 x6 x7 x8) (M * x0 = 0 ∧ M * x1 = 0 ∧ M * x2 = 0 ∧ M * x3 = 0 ∧ M * x4 = 0 ∧ M * x5 = 0 ∧ M * x6 = 0 ∧ M * x7 = 0 ∧ M * x8 = 0) := by
  have hs := (combine (combine (combine (combine (combine (combine (combine (combine (weighted h (x0 + (-1/4 : ℝ) • x1 + (349/1000 : ℝ) • x2 + (-89/100 : ℝ) • x3 + (-303/500 : ℝ) • x4 + (-2/5 : ℝ) • x5 + (457/4000 : ℝ) • x6 + (-57/2000 : ℝ) • x7 + (-101/2000 : ℝ) • x8) (r := 8000) (by norm_num))
      (weighted h (x1 + (-1807/3750 : ℝ) • x2 + (479/1875 : ℝ) • x3 + (97/625 : ℝ) • x4 + (-28/75 : ℝ) • x5 + (4441/15000 : ℝ) • x6 + (-47/500 : ℝ) • x7 + (-19/2500 : ℝ) • x8) (r := 7500) (by norm_num)))
      (weighted h (x2 + (-406843/979717 : ℝ) • x3 + (-353979/1959434 : ℝ) • x4 + (494900/979717 : ℝ) • x5 + (-5008127/7837736 : ℝ) • x6 + (716115/3918868 : ℝ) • x7 + (-183033/1959434 : ℝ) • x8) (r := 7837736/1875) (by norm_num)))
      (weighted h (x3 + (35096115641/117715479642 : ℝ) • x4 + (-23633055950/58857739821 : ℝ) • x5 + (17759914603/470861918568 : ℝ) • x6 + (-3037900279/235430959284 : ℝ) • x7 + (-14302258325/117715479642 : ℝ) • x8) (r := 470861918568/122464625) (by norm_num)))
      (weighted h (x4 + (-6281499985051/16999111125614 : ℝ) • x5 + (-7802335289539/8499555562807 : ℝ) • x6 + (2207408914337/8499555562807 : ℝ) • x7 + (964074645125/33998222251228 : ℝ) • x8) (r := 67996444502456/58857739821) (by norm_num)))
      (weighted h (x5 + (-58705368594692/129097059645119 : ℝ) • x6 + (62422515922446/129097059645119 : ℝ) • x7 + (160614439749331/258194119290238 : ℝ) • x8) (r := 258194119290238/8499555562807) (by norm_num)))
      (weighted h (x6 + (-45226872236154236/54270860203252333 : ℝ) • x7 + (-60464770167794061/54270860203252333 : ℝ) • x8) (r := 54270860203252333/258194119290238) (by norm_num)))
      (weighted h (x7 + (213283151747961211/217185420852072514 : ℝ) • x8) (r := 1085927104260362570/54270860203252333) (by norm_num)))
      (weighted h (x8) (r := 3588042465213349706/108592710426036257) (by norm_num)))
  refine Strict.transfer hs ?_ ?_
  · simp only [gram6, form, conjTranspose_add, conjTranspose_smul, star_trivial,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, tr_add, tr_smul]
    ring
  intro hh
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩ := hh
  have e8 : M * x8 = 0 := by
    simpa only [Matrix.mul_add, mul_smul_comm, smul_zero, add_zero] using h8
  have e7 : M * x7 = 0 := by
    simpa only [Matrix.mul_add, mul_smul_comm, e8, smul_zero, add_zero] using h7
  have e6 : M * x6 = 0 := by
    simpa only [Matrix.mul_add, mul_smul_comm, e7, e8, smul_zero, add_zero] using h6
  have e5 : M * x5 = 0 := by
    simpa only [Matrix.mul_add, mul_smul_comm, e6, e7, e8, smul_zero, add_zero] using h5
  have e4 : M * x4 = 0 := by
    simpa only [Matrix.mul_add, mul_smul_comm, e5, e6, e7, e8, smul_zero, add_zero] using h4
  have e3 : M * x3 = 0 := by
    simpa only [Matrix.mul_add, mul_smul_comm, e4, e5, e6, e7, e8, smul_zero, add_zero] using h3
  have e2 : M * x2 = 0 := by
    simpa only [Matrix.mul_add, mul_smul_comm, e3, e4, e5, e6, e7, e8, smul_zero, add_zero] using h2
  have e1 : M * x1 = 0 := by
    simpa only [Matrix.mul_add, mul_smul_comm, e2, e3, e4, e5, e6, e7, e8, smul_zero, add_zero] using h1
  have e0 : M * x0 = 0 := by
    simpa only [Matrix.mul_add, mul_smul_comm, e1, e2, e3, e4, e5, e6, e7, e8, smul_zero, add_zero] using h0
  exact ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩
