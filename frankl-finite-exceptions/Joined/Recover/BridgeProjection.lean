module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Joined.Recover.BridgeCutGeometry

@[expose] public section

open Diffuse

namespace Window.Recover

/-- A quadratic lower bound for the score increment in terms of the
logarithmic odds, including cuts far from the central width. -/
theorem odds_log_square {y : ℝ} (hy : 0 < y) :
    (Real.log y)^2 ≤ 8*((Real.sqrt y+(Real.sqrt y)⁻¹)/2-1) := by
  let a := Real.log y/4
  have hP : 0 < Real.exp a := Real.exp_pos _
  have hA : Real.exp a * Real.exp a = Real.sqrt y := by
    rw [← Real.exp_add, show a+a=Real.log y*(1/2) by dsimp [a]; ring]
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hy,mul_comm]
  have hS : 2*Real.sinh a^2 = (Real.sqrt y+(Real.sqrt y)⁻¹)/2-1 := by
    rw [Real.sinh_eq,Real.exp_neg,← hA]
    field_simp [hP.ne']
    ring
  have hSa : a^2 ≤ Real.sinh a^2 := by
    obtain h | h := le_total 0 a
    · have hs := Real.self_le_sinh_iff.mpr h
      nlinarith only [mul_le_mul hs hs h (h.trans hs)]
    · have hs := Real.sinh_le_self_iff.mpr h
      have hneg : 0 ≤ -a := neg_nonneg.mpr h
      have hle := neg_le_neg hs
      nlinarith only [mul_le_mul hle hle hneg (hneg.trans hle)]
  dsimp [a] at hSa
  nlinarith only [hSa,hS]

theorem unitPrefix_projection_sq {n j m : ℕ} (hj : 0 < j) (hjn : j < n)
    (hm : 0 < m) (hmn : m < n) :
    ‖unitPrefix n j-inner ℝ (unitPrefix n m) (unitPrefix n j) • unitPrefix n m‖^2 =
      1-(inner ℝ (unitPrefix n j) (unitPrefix n m))^2 := by
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,unitPrefix_norm hj hjn,
    unitPrefix_norm hm hmn,Real.norm_eq_abs,mul_one,sq_abs]
  rw [real_inner_comm (unitPrefix n m)]
  ring

/-- The projection estimate in §9(iv) before bounding the change of odds
from (w) to the nearest pure width. -/
theorem unitPrefix_projection_bound {n j m : ℕ} (hj : 0 < j) (hjn : j < n)
    (hm : 0 < m) (hmn : m < n) {y c : ℝ} (hy : 0 < y) (hc : 0 < c)
    (hOdds : (j : ℝ)*(n-m)/((m : ℝ)*(n-j))=y*c) :
    ‖unitPrefix n j-inner ℝ (unitPrefix n m) (unitPrefix n j) • unitPrefix n m‖ ≤
      Real.sqrt (Real.sqrt (8*((Real.sqrt y+(Real.sqrt y)⁻¹)/2-1))) +
        Real.sqrt |Real.log c| := by
  have hs : 0 ≤ 8*((Real.sqrt y+(Real.sqrt y)⁻¹)/2-1) := (sq_nonneg _).trans (odds_log_square hy)
  have hl : |Real.log y| ≤ Real.sqrt (8*((Real.sqrt y+(Real.sqrt y)⁻¹)/2-1)) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_abs,Real.sq_sqrt hs]
    exact odds_log_square hy
  have h := unitPrefix_inner_log_lower hj hjn hm hmn
  rw [hOdds,Real.log_mul hy.ne' hc.ne'] at h
  have habs := abs_add_le (Real.log y) (Real.log c)
  apply le_of_sq_le_sq _ (by positivity)
  rw [unitPrefix_projection_sq hj hjn hm hmn]
  have h1 := Real.sq_sqrt (Real.sqrt_nonneg (8*((Real.sqrt y+(Real.sqrt y)⁻¹)/2-1)))
  have h2 := Real.sq_sqrt (abs_nonneg (Real.log c))
  have hp : 0 ≤ Real.sqrt (Real.sqrt (8*((Real.sqrt y+(Real.sqrt y)⁻¹)/2-1))) *
      Real.sqrt |Real.log c| := by positivity
  nlinarith only [h,habs,hl,h1,h2,hp]

end Window.Recover
