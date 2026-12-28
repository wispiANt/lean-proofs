module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators
open Set

namespace WindowMerge

noncomputable section

private theorem rpow_add_smaller_increment (a b p : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hp : 2 ≤ p) (hp₃ : p ≤ 3) :
    (a+b)^p-b^p ≤ 12*a*b^(p-1) := by
  by_cases ha₀ : a = 0
  · simp [ha₀]
  have ha₁ : 0 < a := lt_of_le_of_ne ha (Ne.symm ha₀)
  have hb : 0 ≤ b := ha.trans hab
  have hp₀ : 0 ≤ p-1 := by linarith
  have he : b < a+b := by linarith
  obtain ⟨x,hx,hmean⟩ := exists_deriv_eq_slope (fun x : ℝ => x^p) he
    (Real.continuous_rpow_const (by linarith : 0 ≤ p)).continuousOn
    (fun y _ => (Real.hasDerivAt_rpow_const (Or.inr (by linarith : 1 ≤ p))).differentiableAt.differentiableWithinAt)
  have hx₀ : 0 ≤ x := hb.trans hx.1.le
  have hx₁ : x ≤ 2*b := by linarith only [hx.2,hab]
  rw [Real.deriv_rpow_const,show a+b-b=a by ring] at hmean
  have hxpow := Real.rpow_le_rpow hx₀ hx₁ hp₀
  rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hb] at hxpow
  have ht : (2:ℝ)^(p-1) ≤ 4 := by
    calc
      _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by norm_num [Real.rpow_two]
  have hxb := hxpow.trans (mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hb _))
  have hder := mul_le_mul (show p ≤ 3 from hp₃) hxb (Real.rpow_nonneg hx₀ _)
    (show 0 ≤ (3:ℝ) by norm_num)
  rw [hmean] at hder
  have hh := (div_le_iff₀ ha₁).mp hder
  linarith only [hh]

theorem abs_add_rpow_split (x y p : ℝ) (hp : 2 ≤ p) (hp₃ : p ≤ 3) :
    |x+y|^p ≤ |x|^p+|y|^p+12*(|x|^ (p-1)*|y|+|x| * |y|^(p-1)) := by
  have ha := Real.rpow_le_rpow (abs_nonneg (x+y)) (abs_add_le x y) (by linarith : 0 ≤ p)
  rcases le_total |x| |y| with hxy | hyx
  · have h := rpow_add_smaller_increment |x| |y| p (abs_nonneg x) hxy hp hp₃
    have h₀ := Real.rpow_nonneg (abs_nonneg x) p
    have h₁ := mul_nonneg (Real.rpow_nonneg (abs_nonneg x) (p-1)) (abs_nonneg y)
    nlinarith only [ha,h,h₀,h₁]
  · have h := rpow_add_smaller_increment |y| |x| p (abs_nonneg y) hyx hp hp₃
    rw [add_comm |y| |x|] at h
    have h₀ := Real.rpow_nonneg (abs_nonneg y) p
    have h₁ := mul_nonneg (abs_nonneg x) (Real.rpow_nonneg (abs_nonneg y) (p-1))
    nlinarith only [ha,h,h₀,h₁]

theorem weighted_abs_power_from_second {X : Type*} [Fintype X]
    (w f : X → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (r : ℝ) (hr₀ : 0 ≤ r) (hr₂ : r ≤ 2) :
    (∑ i, w i*|f i|^r) ≤ (∑ i, w i*(f i)^2)^(r/2) := by
  have hc := Real.concaveOn_rpow (show 0 ≤ r/2 by linarith) (show r/2 ≤ 1 by linarith)
  have hj := hc.le_map_sum (t := Finset.univ) (fun i _ => hw i) hn
    (fun i _ => show (f i)^2 ∈ Ici (0 : ℝ) from Set.mem_Ici.mpr (sq_nonneg (f i)))
  have he (i : X) : ((f i)^2)^(r/2) = |f i|^r := by
    rw [← sq_abs,← Real.rpow_natCast,← Real.rpow_mul (abs_nonneg _)]
    congr 1
    ring
  simpa only [smul_eq_mul,he] using hj

/-- The independent sum in §14.1 costs the original two h-moments and
an error controlled only by the sum of the second moments. -/
theorem independent_split_power {X Y : Type*} [Fintype X] [Fintype Y]
    (w f : X → ℝ) (q g : Y → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, 0 ≤ q i)
    (hwn : ∑ i, w i = 1) (hqn : ∑ i, q i = 1)
    (p : ℝ) (hp : 2 ≤ p) (hp₃ : p ≤ 3) :
    (∑ x, ∑ y, w x*q y*|f x+g y|^p) ≤
      (∑ x, w x*|f x|^p)+(∑ y, q y*|g y|^p)+
        24*((∑ x, w x*(f x)^2)+(∑ y, q y*(g y)^2))^(p/2) := by
  let V := ∑ x, w x*(f x)^2
  let W := ∑ y, q y*(g y)^2
  let M (r : ℝ) := ∑ x, w x*|f x|^r
  let N (r : ℝ) := ∑ y, q y*|g y|^r
  have hV : 0 ≤ V := Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  have hW : 0 ≤ W := Finset.sum_nonneg fun y _ => mul_nonneg (hq y) (sq_nonneg _)
  have hM (r : ℝ) : 0 ≤ M r := Finset.sum_nonneg fun x _ =>
    mul_nonneg (hw x) (Real.rpow_nonneg (abs_nonneg _) _)
  have hN (r : ℝ) : 0 ≤ N r := Finset.sum_nonneg fun y _ =>
    mul_nonneg (hq y) (Real.rpow_nonneg (abs_nonneg _) _)
  have hm (r : ℝ) (hr₀ : 0 ≤ r) (hr₂ : r ≤ 2) : M r ≤ (V+W)^(r/2) :=
    (weighted_abs_power_from_second w f hw hwn r hr₀ hr₂).trans
      (Real.rpow_le_rpow hV (le_add_of_nonneg_right hW) (div_nonneg hr₀ (by norm_num)))
  have hn (r : ℝ) (hr₀ : 0 ≤ r) (hr₂ : r ≤ 2) : N r ≤ (V+W)^(r/2) :=
    (weighted_abs_power_from_second q g hq hqn r hr₀ hr₂).trans
      (Real.rpow_le_rpow hW (le_add_of_nonneg_left hV) (div_nonneg hr₀ (by norm_num)))
  have hmix :
      M (p-1)*N 1+M 1*N (p-1) ≤ 2*(V+W)^(p/2) := by
    have hnp : 0 ≤ (V+W)^((p-1)/2) := Real.rpow_nonneg (add_nonneg hV hW) _
    have hn1 : 0 ≤ (V+W)^((1:ℝ)/2) := Real.rpow_nonneg (add_nonneg hV hW) _
    have h₁ := mul_le_mul (hm (p-1) (by linarith) (by linarith))
      (hn 1 (by norm_num) (by norm_num)) (hN 1) hnp
    have h₂ := mul_le_mul (hm 1 (by norm_num) (by norm_num))
      (hn (p-1) (by linarith) (by linarith)) (hN (p-1)) hn1
    have hmul : (V+W)^((p-1)/2)*(V+W)^((1:ℝ)/2) = (V+W)^(p/2) := by
      by_cases hz : V+W = 0
      · rw [hz]
        simp [Real.zero_rpow (show (p-1)/2 ≠ 0 by linarith),
          Real.zero_rpow (show p/2 ≠ 0 by linarith)]
      · rw [← Real.rpow_add (lt_of_le_of_ne (add_nonneg hV hW) (Ne.symm hz))]
        congr 1
        ring
    rw [hmul] at h₁
    rw [mul_comm ((V+W)^((1:ℝ)/2)),hmul] at h₂
    linarith only [h₁,h₂]
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (abs_add_rpow_split (f x) (g y) p hp hp₃)
      (mul_nonneg (hw x) (hq y))).trans ?_
  have hf (x : X) (y : Y) :
      w x*q y*(|f x|^p+|g y|^p+12*(|f x|^(p-1)*|g y|+|f x| * |g y|^(p-1))) =
        (w x*|f x|^p)*q y+w x*(q y*|g y|^p)+
          12*((w x*|f x|^(p-1))*(q y*|g y|)+(w x*|f x|)*(q y*|g y|^(p-1))) := by ring
  simp only [hf,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,hqn,hwn,mul_one,one_mul]
  have ht := add_le_add_left (mul_le_mul_of_nonneg_left hmix (by norm_num : (0:ℝ) ≤ 12)) (M p+N p)
  convert ht using 1 <;> simp [M,N,Real.rpow_one,V,W] <;> ring

end
end WindowMerge
