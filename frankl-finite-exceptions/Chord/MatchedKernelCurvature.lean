module

public import Chord.RatioEqualKernel
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-! Curvature of the positive endpoint as a function of the distance
between equal-kernel endpoints. -/

open Set Real

namespace Chord

private theorem sinh_div_monotone : MonotoneOn (fun x : ℝ => sinh x/x) (Ioi 0) := by
  let F (x : ℝ) := x*cosh x-sinh x
  have hD (x : ℝ) : HasDerivAt F (x*sinh x) x := by
    convert (((hasDerivAt_id x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)) using 1
    · rfl
    · simp only [id_eq,one_mul]
      ring
  have hM : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x _ => (hD x).continuousAt.continuousWithinAt
    · exact fun x _ => (hD x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hD x).deriv]
      have h : 0 ≤ x := (mem_Ioi.mp hx).le
      exact mul_nonneg h (sinh_nonneg_iff.mpr h)
  have hF (x : ℝ) (hx : 0 ≤ x) : 0 ≤ F x := by
    have h := hM (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr hx) hx
    simpa only [F,zero_mul,sinh_zero,sub_zero] using h
  have hQ (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun t : ℝ => sinh t/t) (F x/x^2) x := by
    convert (hasDerivAt_sinh x).div (hasDerivAt_id x) hx.ne' using 1
    · rfl
    · simp only [F,id_eq,mul_one,mul_comm x]
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · exact fun x hx => (hQ x hx).continuousAt.continuousWithinAt
  · rw [isOpen_Ioi.interior_eq]
    exact fun x hx => (hQ x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [isOpen_Ioi.interior_eq] at hx
    rw [(hQ x hx).deriv]
    exact div_nonneg (hF x hx.le) (sq_nonneg x)

noncomputable def logExpGap (a t : ℝ) : ℝ := log (exp (a*t)-1)

noncomputable def logExpGapSlope (a t : ℝ) : ℝ := a*exp (a*t)/(exp (a*t)-1)

noncomputable def expGapCurvature (a t : ℝ) : ℝ := a^2*exp (a*t)/(exp (a*t)-1)^2

theorem hasDerivAt_logExpGap {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (logExpGap a) (logExpGapSlope a t) t := by
  have he : 0 < exp (a*t)-1 := sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos ha ht))
  have hp := ((((hasDerivAt_id t).const_mul a).exp).sub_const 1).log he.ne'
  convert hp using 1
  · rfl
  · simp only [logExpGapSlope,id_eq,mul_one]
    ring

theorem hasDerivAt_logExpGapSlope {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (logExpGapSlope a) (-expGapCurvature a t) t := by
  have he : 0 < exp (a*t)-1 := sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos ha ht))
  have h := ((hasDerivAt_id t).const_mul a).exp
  convert (h.const_mul a).div (h.sub_const 1) he.ne' using 1
  · rfl
  · simp only [expGapCurvature,id_eq,mul_one]
    field_simp [he.ne']
    ring

theorem expGapCurvature_antitone {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) :
    expGapCurvature b t ≤ expGapCurvature a t := by
  have hb := ha.trans_le hab
  have he (c : ℝ) (hc : 0 < c) :
      expGapCurvature c t = (c/sinh (c*t/2))^2/4 := by
    have h := exp_pos (c*t/2)
    have hp : 0 < exp (c*t)-1 := sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hc ht))
    have hE : exp (c*t/2)*exp (c*t/2) = exp (c*t) := by
      rw [← exp_add]
      congr 1
      ring
    rw [expGapCurvature,sinh_eq,exp_neg,← hE]
    have hS : 0 < exp (c*t/2)-(exp (c*t/2))⁻¹ := by
      apply (sub_pos.mpr _)
      rw [← one_div]
      exact (div_lt_iff₀ h).mpr (by rw [hE]; exact one_lt_exp_iff.mpr (mul_pos hc ht))
    field_simp [h.ne',hS.ne',show exp (c*t/2)*exp (c*t/2)-1 ≠ 0 by simpa only [hE] using hp.ne']
    ring
  have hx : 0 < a*t/2 := by positivity
  have hy : 0 < b*t/2 := by positivity
  have hh := sinh_div_monotone (show a*t/2 ∈ Ioi 0 from hx) (show b*t/2 ∈ Ioi 0 from hy)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hab ht.le) (by norm_num))
  have hSₐ : 0 < sinh (a*t/2) := sinh_pos_iff.mpr hx
  have hSᵦ : 0 < sinh (b*t/2) := sinh_pos_iff.mpr hy
  have hclear := (div_le_div_iff₀ hx hy).mp hh
  have hRatio : b/sinh (b*t/2) ≤ a/sinh (a*t/2) := by
    apply (div_le_div_iff₀ hSᵦ hSₐ).mpr
    apply (mul_le_mul_iff_of_pos_right (half_pos ht)).mp
    nlinarith only [hclear]
  rw [he b hb,he a ha]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hb.le hSᵦ.le) hRatio 2) (by norm_num)

noncomputable def positiveEndpointAtDistance (m t : ℝ) : ℝ :=
  log ((1-m)/m)+logExpGap m t-logExpGap (1-m) t+(1-m)*t

theorem positiveEndpointAtDistance_concave {m : ℝ} (hm : 0 < m) (hm' : m ≤ 1/2) :
    ConcaveOn ℝ (Ioi (0 : ℝ)) (positiveEndpointAtDistance m) := by
  have hM : 0 < 1-m := by linarith only [hm']
  let D (t : ℝ) := logExpGapSlope m t-logExpGapSlope (1-m) t+(1-m)
  have hF (t : ℝ) (ht : 0 < t) :
      HasDerivAt (positiveEndpointAtDistance m) (D t) t := by
    have h₁ := (hasDerivAt_logExpGap hm ht).const_add (log ((1-m)/m))
    have h₂ := hasDerivAt_logExpGap hM ht
    have h₃ := (hasDerivAt_id t).const_mul (1-m)
    convert (h₁.sub h₂).add h₃ using 1
    · rfl
    · simp only [D,mul_one]
  have hD (t : ℝ) (ht : 0 < t) :
      HasDerivAt D (-expGapCurvature m t+expGapCurvature (1-m) t) t := by
    have h₁ := hasDerivAt_logExpGapSlope hm ht
    have h₂ := hasDerivAt_logExpGapSlope hM ht
    simpa only [D,sub_neg_eq_add,Pi.sub_apply] using (h₁.sub h₂).add_const (1-m)
  apply AntitoneOn.concaveOn_of_deriv (convex_Ioi _)
  · exact fun t ht => (hF t ht).continuousAt.continuousWithinAt
  · rw [isOpen_Ioi.interior_eq]
    exact fun t ht => (hF t ht).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioi.interior_eq]
    have hanti : AntitoneOn D (Ioi 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
      · exact fun t ht => (hD t ht).continuousAt.continuousWithinAt
      · rw [isOpen_Ioi.interior_eq]
        exact fun t ht => (hD t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [isOpen_Ioi.interior_eq] at ht
        rw [(hD t ht).deriv]
        have he := expGapCurvature_antitone hm (show m ≤ 1-m by linarith only [hm']) ht
        linarith only [he]
    intro x hx y hy hxy
    rw [(hF x hx).deriv,(hF y hy).deriv]
    exact hanti hx hy hxy

end Chord
