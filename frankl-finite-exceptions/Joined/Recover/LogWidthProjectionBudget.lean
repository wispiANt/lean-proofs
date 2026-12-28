module

public import Joined.Recover.LogWidthEnlarge
public import Joined.Recover.NearestWidthEstimates

@[expose] public section

open Diffuse

namespace Window.Recover

/-- Equation (9.1) and the nearest-width log odds give the transverse
projection bound used to absorb the enlargement. -/
theorem log_width_projection_budget (a : Parameters) (ha : a.Valid) (hu : 0 ≤ a.u)
    (hd : 0 < a.d) {m j : ℕ}
    (hm : 0 < m) (hmn : m < a.n) (hj : 0 < j) (hjn : j < a.n)
    (hW : 16 ≤ a.W) (hmw : |(m : ℝ)-a.w| ≤ a.r) :
    let σ := Real.sqrt (a.p*(1-a.p))
    let s := ((a.t : ℝ)+(a.u : ℝ)*j/a.n)/((a.r : ℝ)*σ*‖prefixVec a.n j‖*a.Z)-1
    ‖unitPrefix a.n j - inner ℝ (unitPrefix a.n m) (unitPrefix a.n j) • unitPrefix a.n m‖ ≤
      3*(s^(1/4 : ℝ)+(Real.sqrt a.W)⁻¹) := by
  dsimp only
  obtain ⟨hn,_,_,_,_,_,hwn⟩ := width_center_identities a ha hu hd
  have hr : (0 : ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 3).trans_le ha.1)
  have hWp : 0 < a.W := by linarith only [hW]
  have hw : 0 < a.w := mul_pos hr hWp
  have hnj : (j : ℝ) < a.n := by exact_mod_cast hjn
  have hnm : (m : ℝ) < a.n := by exact_mod_cast hmn
  let y := (j : ℝ)*(a.n-a.w)/(a.w*(a.n-j))
  let Y := (m : ℝ)*(a.n-a.w)/(a.w*(a.n-m))
  have hNear : 0 < Y ∧ |Y-1| ≤ 3/a.W ∧
      (Real.sqrt Y+(Real.sqrt Y)⁻¹)/2-1 ≤ 9/a.W^2 ∧ |Real.log Y| ≤ 6/a.W :=
    nearest_width_odds_error hn (by exact_mod_cast hm) hnm hr hW hwn hmw
  have hWn : 0 < (a.n : ℝ)-a.w := by linarith only [hwn,hn]
  have hy : 0 < y := div_pos (mul_pos (by exact_mod_cast hj) hWn) (mul_pos hw (sub_pos.mpr hnj))
  have he : (j : ℝ)*(a.n-m)/((m : ℝ)*(a.n-j))=y*Y⁻¹ := by
    dsimp [y,Y]
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    field_simp [hw.ne',hWn.ne',hm'.ne',(sub_pos.mpr hnm).ne',(sub_pos.mpr hnj).ne'] <;> ring
  have hs := unitPrefix_projection_bound hj hjn hm hmn hy (inv_pos.mpr hNear.1) he
  rw [Real.log_inv,abs_neg] at hs
  let σ := Real.sqrt (a.p*(1-a.p))
  let s := ((a.t : ℝ)+(a.u : ℝ)*j/a.n)/((a.r : ℝ)*σ*‖prefixVec a.n j‖*a.Z)-1
  have hbar := bridge_parameters_ratio a ha hu hd hj hjn
  change ((a.t : ℝ)+(a.u : ℝ)*j/a.n)/((a.r : ℝ)*σ*‖prefixVec a.n j‖*a.Z) =
    (Real.sqrt y+(Real.sqrt y)⁻¹)/2 ∧ _ at hbar
  have hS : (Real.sqrt y+(Real.sqrt y)⁻¹)/2-1=s := by dsimp only [s]; rw [hbar.1]
  have hs₀ : 0 ≤ s := sub_nonneg.mpr hbar.2
  rw [hS] at hs
  have h₁ : Real.sqrt (Real.sqrt (8*s)) ≤ 3*s^(1/4 : ℝ) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8),Real.sqrt_mul (Real.sqrt_nonneg 8)]
    rw [show Real.sqrt (Real.sqrt s)=s^(1/4 : ℝ) by
      rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hs₀]; norm_num]
    have h : Real.sqrt (Real.sqrt 8) ≤ 3 := by
      apply (Real.sqrt_le_left (by norm_num)).mpr
      apply (Real.sqrt_le_left (by norm_num)).mpr
      norm_num
    exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hs₀ _)
  have h₂ : Real.sqrt |Real.log Y| ≤ 3*(Real.sqrt a.W)⁻¹ := by
    refine (Real.sqrt_le_sqrt hNear.2.2.2).trans ?_
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 6),div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  exact hs.trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Window.Recover
