module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Joined.PoissonWeights

@[expose] public section

/-! Elementary weight bounds for integration by parts in §5.1. -/

open Set MeasureTheory

noncomputable section

namespace Diffuse

private theorem tilt_denom_lower (y : ℝ) (hy : 0 < y) :
    y/(1+y) ≤ 1-Real.exp (-y) := by
  have h₁ : 0 < 1+y := by positivity
  have h₂ := Real.add_one_le_exp y
  have h := one_div_le_one_div_of_le h₁ (by simpa [add_comm] using h₂)
  rw [Real.exp_neg, ← one_div]
  calc
    _ = 1-1/(1+y) := by field_simp; ring
    _ ≤ _ := sub_le_sub_left h _

theorem poisson_positive_weight_near_zero (a y : ℝ) (ha : 0 < a)
    (hy : 0 < y) (hy' : y ≤ 1) :
    0 ≤ positiveTiltWeight a y ∧ positiveTiltWeight a y ≤ 2/y ∧
      |positiveTiltWeightDeriv a y| ≤ 4*(a+1)/y^2 := by
  let v := 1-Real.exp (-y)
  let e := Real.exp (-a*y)
  let f := Real.exp (-y)
  have hv : 0 < v := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hy))
  have hv₁ : v ≤ 1 := by dsimp [v]; linarith [Real.exp_nonneg (-y)]
  have hv₂ : y/2 ≤ v := by
    refine (div_le_div_of_nonneg_left hy.le (by positivity : 0 < 1+y) (by linarith)).trans ?_
    exact tilt_denom_lower y hy
  have he : 0 ≤ e ∧ e ≤ 1 := ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hy.le)⟩
  have hf : 0 ≤ f ∧ f ≤ 1 := ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (by linarith)⟩
  change 0 ≤ e/v ∧ e/v ≤ 2/y ∧ |(-a*e*v-e*f)/v^2| ≤ 4*(a+1)/y^2
  have habs : |(-a*e*v-e*f)/v^2| = (a*e*v+e*f)/v^2 := by
    have hn : -a*e*v-e*f ≤ 0 := by nlinarith only [mul_nonneg (mul_nonneg ha.le he.1) hv.le,mul_nonneg he.1 hf.1]
    rw [abs_div, abs_of_nonneg (sq_nonneg (v : ℝ)),abs_of_nonpos hn]
    congr 1
    ring
  rw [habs]
  refine ⟨div_nonneg he.1 hv.le,(div_le_div_iff₀ hv hy).mpr ?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_right he.2 hy.le
    linarith
  · have hev : e*v ≤ 1 := (mul_le_of_le_one_left hv.le he.2).trans hv₁
    have hef : e*f ≤ 1 := (mul_le_of_le_one_left hf.1 he.2).trans hf.2
    have he' : a*e*v+e*f ≤ a+1 := by
      have h := mul_le_mul_of_nonneg_left hev ha.le
      nlinarith only [h,hef]
    refine (div_le_div_of_nonneg_right he' (sq_nonneg _)).trans ?_
    apply (div_le_div_iff₀ (sq_pos_of_pos hv) (sq_pos_of_pos hy)).mpr
    have hv' := pow_le_pow_left₀ (show 0 ≤ y/2 by positivity) hv₂ 2
    nlinarith only [mul_le_mul_of_nonneg_left hv' (show 0 ≤ 4*(a+1) by positivity)]

theorem poisson_positive_weight_far (a y : ℝ) (ha : 0 < a) (hy : 1 ≤ y) :
    0 ≤ positiveTiltWeight a y ∧ positiveTiltWeight a y ≤ 2*Real.exp (-a*y) ∧
      |positiveTiltWeightDeriv a y| ≤ 4*(a+1)*Real.exp (-a*y) := by
  let v := 1-Real.exp (-y)
  let e := Real.exp (-a*y)
  let f := Real.exp (-y)
  have hv : 1/2 ≤ v := by
    exact ((le_div_iff₀ (by linarith : 0 < 1+y)).mpr (by linarith : (1/2:ℝ)*(1+y) ≤ y)).trans
      (tilt_denom_lower y (by linarith))
  have hv₀ : 0 < v := by linarith
  have hv₁ : v ≤ 1 := by dsimp [v]; linarith [Real.exp_nonneg (-y)]
  have he : 0 ≤ e := Real.exp_nonneg _
  have hf : 0 ≤ f ∧ f ≤ 1 := ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (by linarith)⟩
  change 0 ≤ e/v ∧ e/v ≤ 2*e ∧ |(-a*e*v-e*f)/v^2| ≤ 4*(a+1)*e
  have habs : |(-a*e*v-e*f)/v^2| = (a*e*v+e*f)/v^2 := by
    have hn : -a*e*v-e*f ≤ 0 := by nlinarith only [mul_nonneg (mul_nonneg ha.le he) hv₀.le,mul_nonneg he hf.1]
    rw [abs_div,abs_of_nonneg (sq_nonneg (v : ℝ)),abs_of_nonpos hn]
    congr 1
    ring
  refine ⟨div_nonneg he hv₀.le,(div_le_iff₀ hv₀).mpr ?_,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left hv he]
  · rw [habs]
    apply (div_le_iff₀ (sq_pos_of_pos hv₀)).mpr
    have h₁ := mul_le_mul_of_nonneg_left hv₁ (mul_nonneg ha.le he)
    have h₂ := mul_le_mul_of_nonneg_left hf.2 he
    have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hv 2)
      (show 0 ≤ 4*(a+1)*e by positivity)
    nlinarith only [h₁,h₂,h₃]

end Diffuse
