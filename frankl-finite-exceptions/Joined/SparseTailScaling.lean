module

public import Joined.SparseQuantileInvert
public import Joined.SparseTailMoment

@[expose] public section

/-! From the relative lattice sum to the standard normal tail. -/

open Set MeasureTheory ProbabilityTheory

noncomputable section

namespace Diffuse

private theorem lattice_gap_eq (a δ : ℝ) :
    Real.exp (-(a^2/2)) * (∑' j : ℕ, Real.exp (-(((a+δ*j)^2-a^2)/2))) =
      ∑' j : ℕ, splitGaussianKernel (a+δ*j) := by
  rw [← tsum_mul_left]
  congr 1
  funext j
  rw [splitGaussianKernel, ← Real.exp_add]
  congr 1
  ring

private theorem stdGaussian_halfTail_kernel (a : ℝ) :
    (gaussianReal 0 1).real (Ioi a) = (1/Real.sqrt (2*Real.pi)) * splitGaussianTail a := by
  have hc (x : ℝ) :
      gaussianPDFReal 0 1 x = (1/Real.sqrt (2*Real.pi))*splitGaussianKernel x := by
    simp [gaussianPDFReal_def, splitGaussianKernel, neg_div]
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal]
  · simp_rw [hc]
    exact integral_const_mul _ _
  · exact integral_nonneg (gaussianPDFReal_nonneg _ _)

/-- Combine the error in the reference atom, the relative profile
error, and the uniform Gaussian lattice comparison. -/
theorem split_relative_tail_scaling (a δ p Q b E : ℝ) (ha : 0 ≤ a) (hδ : 0 < δ)
    (hp : 0 ≤ p) (hb : 0 ≤ b ∧ b ≤ 1/2)
    (hamp : |p*Real.sqrt (2*Real.pi)/δ-1| ≤ b)
    (hprofile :
      let G := ∑' j : ℕ, Real.exp (-(((a+δ*j)^2-a^2)/2))
      p*Real.exp (-(a^2/2))*Real.exp (-E)*G ≤ Q ∧
        Q ≤ p*Real.exp (-(a^2/2))*Real.exp E*G) :
    let F := E+2*b+Real.exp (3/2)*δ*(1+a)
    Real.exp (-F)*(gaussianReal 0 1).real (Ioi a) ≤ Q ∧
      Q ≤ Real.exp F*(gaussianReal 0 1).real (Ioi a) := by
  intro F
  let Z := Real.sqrt (2*Real.pi)
  let I := splitGaussianTail a
  let S := δ*(∑' j : ℕ, splitGaussianKernel (a+δ*j))
  let H := p*Z/δ
  let D := Real.exp (3/2)*δ*(1+a)
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hI : 0 ≤ I := integral_nonneg fun _ => Real.exp_nonneg _
  have hS : I ≤ S ∧ S ≤ (1+D)*I := splitGaussian_lattice_tail a δ ha hδ
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hH : Real.exp (-(2*b)) ≤ H ∧ H ≤ Real.exp b := by
    have hl : Real.exp (-(2*b)) ≤ 1-b := by
      rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
      have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*b))
        (show 0 ≤ 1-b by linarith [hb.2])
      nlinarith [mul_nonneg hb.1 (show 0 ≤ 1-2*b by linarith [hb.2])]
    exact ⟨hl.trans (by linarith [(abs_le.mp hamp).1]),
      (show H ≤ 1+b by linarith [(abs_le.mp hamp).2]).trans (by linarith [Real.add_one_le_exp b])⟩
  have hlo (e : ℝ) : p*Real.exp (-(a^2/2))*Real.exp e*
      (∑' j : ℕ, Real.exp (-(((a+δ*j)^2-a^2)/2))) = Real.exp e * H * (S/Z) := by
    rw [show p*Real.exp (-(a^2/2))*Real.exp e*
        (∑' j : ℕ, Real.exp (-(((a+δ*j)^2-a^2)/2))) =
      Real.exp e*p*(Real.exp (-(a^2/2))*(∑' j : ℕ, Real.exp (-(((a+δ*j)^2-a^2)/2)))) by ring,
      lattice_gap_eq]
    dsimp [H,S]
    field_simp [hδ.ne',hZ.ne']
  dsimp only at hprofile
  rw [hlo (-E),hlo E] at hprofile
  rw [stdGaussian_halfTail_kernel]
  change Real.exp (-F)*((1/Z)*I) ≤ Q ∧ Q ≤ Real.exp F*((1/Z)*I)
  rw [one_div_mul_eq_div]
  have hH₀ : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨?_,?_⟩
  · refine le_trans ?_ hprofile.1
    calc
      _ ≤ Real.exp (-(E+2*b))*(I/Z) := by
        apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) (by positivity)
        dsimp [F,D] at *
        linarith
      _ = (Real.exp (-E)*Real.exp (-(2*b)))*(I/Z) := by rw [← Real.exp_add]; congr 2; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hH.1 (Real.exp_nonneg _))
        (div_le_div_of_nonneg_right hS.1 hZ.le) (by positivity) (by positivity)
  · refine hprofile.2.trans ?_
    calc
      _ ≤ (Real.exp E*Real.exp b)*(Real.exp D*(I/Z)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hH.2 (Real.exp_nonneg E)) ?_ (div_nonneg (hI.trans hS.1) hZ.le) (by positivity)
        have he : 1+D ≤ Real.exp D := by linarith [Real.add_one_le_exp D]
        have hh := hS.2.trans (mul_le_mul_of_nonneg_right he hI)
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hh hZ.le
      _ = Real.exp (E+b+D)*(I/Z) := by rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
        change E+b+D ≤ E+2*b+D
        linarith [hb.1])) (div_nonneg hI hZ.le)

end Diffuse
