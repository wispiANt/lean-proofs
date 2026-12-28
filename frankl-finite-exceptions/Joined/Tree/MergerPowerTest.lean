module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Joined.Tree.RepairMoment

@[expose] public section

open Set

namespace WindowTree

private theorem bounded_rpow_difference (x y U h : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxU : x ≤ U) (hyU : y ≤ U)
    (hh : 1 ≤ h) :
    |x^h-y^h| ≤ h*U^(h-1)*|x-y| := by
  have hmono (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ U) :
      b^h-a^h ≤ h*U^(h-1)*(b-a) := by
    rcases hab.eq_or_lt with rfl | hab
    · simp
    obtain ⟨t,ht,hd⟩ := exists_deriv_eq_slope (fun x : ℝ => x^h) hab
      (Real.continuous_rpow_const (by linarith : 0 ≤ h)).continuousOn
      (fun x _ => (Real.hasDerivAt_rpow_const (Or.inr hh)).differentiableAt.differentiableWithinAt)
    have hder : h*t^(h-1) ≤ h*U^(h-1) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ha.trans ht.1.le) (ht.2.le.trans hb)
        (by linarith)) (by linarith)
    rw [Real.deriv_rpow_const] at hd
    rw [hd] at hder
    exact (div_le_iff₀ (sub_pos.mpr hab)).mp hder
  rcases le_total y x with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hy hxy (by linarith))),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hmono y x hy hxy hxU
  · rw [abs_sub_comm (x^h) (y^h),abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hx hyx (by linarith))),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hmono x y hx hyx hyU

/-- The first difference of the centered power test at the earlier
total rank is controlled by the two rank weights. -/
theorem merger_power_first_difference (i j : ℤ) (μ ν h : ℝ) (hh : 2 ≤ h) (hh' : h ≤ 3) :
    let φ (k : ℤ) := |(k : ℝ)-(μ+ν)|^h
    |φ (i+j-1)-φ (i+j-2)| ≤
      12*((1+|(i : ℝ)-μ|)^(h-1)+(1+|(j : ℝ)-ν|)^(h-1)) := by
  intro φ
  let x := (i : ℝ)-μ
  let y := (j : ℝ)-ν
  let a := 1+|x|
  let b := 1+|y|
  let U := a+b
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hxy : |x+y| ≤ |x|+|y| := abs_add_le x y
  have hx₁ : |x+y-1| ≤ U := by
    have ht := abs_add_le (x+y) (-1)
    norm_num [← sub_eq_add_neg] at ht
    dsimp only [U,a,b]
    linarith only [ht,hxy]
  have hx₂ : |x+y-2| ≤ U := by
    have ht := abs_add_le (x+y) (-2)
    norm_num [← sub_eq_add_neg] at ht
    dsimp only [U,a,b]
    linarith only [ht,hxy]
  have hφ (k : ℤ) : φ (i+j-k) = |x+y-(k : ℝ)|^h := by
    dsimp [φ,x,y]
    push_cast
    congr 2
    ring
  have hdist : |(|x+y-1|)-(|x+y-2|)| ≤ 1 := by
    have h := abs_abs_sub_abs_le_abs_sub (x+y-1) (x+y-2)
    simpa only [show x+y-1-(x+y-2) = (1 : ℝ) by ring,abs_one] using h
  have hU : U^(h-1) ≤ 4*(a^(h-1)+b^(h-1)) := by
    have he : (2 : ℝ)^(h-1) ≤ 4 := by
      calc
        _ ≤ (2 : ℝ)^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 := by norm_num [Real.rpow_two]
    have hfac (s : ℝ) (hs : 0 ≤ s) (hle : U ≤ 2*s) :
        U^(h-1) ≤ 4*s^(h-1) := by
      refine (Real.rpow_le_rpow (add_nonneg ha hb) hle (by linarith)).trans ?_
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs]
      exact mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hs _)
    rcases le_total a b with hab | hba
    · exact (hfac b hb (by dsimp only [U]; linarith)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg ha _)) (by norm_num))
    · exact (hfac a ha (by dsimp only [U]; linarith)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hb _)) (by norm_num))
  rw [hφ,hφ]
  push_cast
  calc
    _ ≤ h*U^(h-1)*|(|x+y-1|)-(|x+y-2|)| :=
      bounded_rpow_difference _ _ U h (abs_nonneg _) (abs_nonneg _) hx₁ hx₂ (by linarith)
    _ ≤ h*U^(h-1) := mul_le_of_le_one_right (by positivity) hdist
    _ ≤ _ := by
      have ht := mul_le_mul hh' hU (Real.rpow_nonneg (add_nonneg ha hb) _) (by norm_num : (0 : ℝ) ≤ 3)
      dsimp only [a,b,x,y] at ht ⊢
      linarith only [ht]

/-- The centered power test has nonnegative second differences at all
integer ranks, so a negative disjoint covariance can be discarded. -/
theorem merger_power_second_difference (i : ℤ) (μ h : ℝ) (hh : 1 ≤ h) :
    let φ (k : ℤ) := |(k : ℝ)-μ|^h
    0 ≤ (φ i-φ (i-1))-(φ (i-1)-φ (i-2)) := by
  intro φ
  let a := (i : ℝ)-μ
  let b := (i : ℝ)-2-μ
  have ht₀ := abs_add_le (a/2) (b/2)
  rw [abs_div,abs_div,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ht₀
  have ht := Real.rpow_le_rpow (abs_nonneg (a/2+b/2)) ht₀ (by linarith : 0 ≤ h)
  have hj := (convexOn_rpow hh).2 (show |a| ∈ Ici (0 : ℝ) from Set.mem_Ici.mpr (abs_nonneg _))
    (show |b| ∈ Ici (0 : ℝ) from Set.mem_Ici.mpr (abs_nonneg _)) (show (0 : ℝ) ≤ 1/2 by norm_num)
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (1/2 : ℝ)+1/2=1 by norm_num)
  simp only [smul_eq_mul,one_div] at hj
  have he : |a|/2+|b|/2 = (2 : ℝ)⁻¹*|a|+(2 : ℝ)⁻¹*|b| := by ring
  rw [he] at ht
  have hmid : a/2+b/2 = ((i-1 : ℤ) : ℝ)-μ := by dsimp [a,b]; push_cast; ring
  have hb : b = ((i-2 : ℤ) : ℝ)-μ := by dsimp [b]; push_cast; ring
  rw [hmid,hb] at ht
  rw [hb] at hj
  have hc := ht.trans hj
  change φ (i-1) ≤ (2 : ℝ)⁻¹*φ i+(2 : ℝ)⁻¹*φ (i-2) at hc
  norm_num at hc
  linarith only [hc]

end WindowTree
