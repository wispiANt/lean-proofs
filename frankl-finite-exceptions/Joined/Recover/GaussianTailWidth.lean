module

public import Mathlib.Tactic
public import Joined.G4Half.Normal

@[expose] public section

open HalfBound MeasureTheory

namespace Window.Recover

/-- Lower Mills estimate by integrating a segment of length (1+z)⁻¹. -/
theorem gaussian_tail_lower {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (-2)*phi (-z)/(1+z) ≤ Phi (-z) := by
  let ρ := (1+z)⁻¹
  have hden : 0 < 1+z := by linarith only [hz]
  have hρ : 0 < ρ := inv_pos.mpr hden
  have hρ₁ : ρ ≤ 1 := (inv_le_one₀ hden).mpr (by linarith only [hz])
  have hρz : ρ*z ≤ 1 := by
    have he : ρ*(1+z)=1 := inv_mul_cancel₀ hden.ne'
    linarith only [he,hρ]
  have hIntegral : ∫ _x in (-z-ρ)..(-z), Real.exp (-2)*phi (-z) ≤
      ∫ x in (-z-ρ)..(-z), phi x := by
    apply intervalIntegral.integral_mono_on (by linarith only [hρ.le]) (by simp)
      (continuous_phi.intervalIntegrable _ _)
    intro x hx
    simp only [Set.mem_Icc] at hx
    rw [phi_eq,phi_eq,mul_left_comm,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hsq := mul_le_mul_of_nonneg_right (show -x ≤ z+ρ by linarith only [hx.1])
      (show 0 ≤ -x by linarith only [hx.2,hz])
    have hs := mul_le_mul_of_nonneg_left (show -x ≤ z+ρ by linarith only [hx.1])
      (show 0 ≤ z+ρ by positivity)
    have hr := mul_le_mul_of_nonneg_right hρ₁ hρ.le
    nlinarith only [hsq,hs,hr,hρ₁,hρz]
  rw [intervalIntegral.integral_const,← Phi_sub] at hIntegral
  have hc : (-z-(-z-ρ)) = ρ := by ring
  rw [hc,smul_eq_mul] at hIntegral
  rw [div_eq_mul_inv,mul_comm]
  exact hIntegral.trans (sub_le_self _ (Phi_pos _).le)

/-- The gain across a sliver around a large negative normal quantile. -/
theorem gaussian_tail_sliver {z h : ℝ} (hz : 0 ≤ z) (hh : 0 ≤ h) (hzh : z*h ≤ 1) :
    Phi (-z+h)-Phi (-z-h) ≤ 2*Real.exp 3*h*(1+z)*Phi (-z) := by
  have hI : ∫ x in (-z-h)..(-z+h), phi x ≤
      ∫ _x in (-z-h)..(-z+h), Real.exp 1*phi (-z) := by
    apply intervalIntegral.integral_mono_on (by linarith only [hh])
      (continuous_phi.intervalIntegrable _ _) (by simp)
    intro x hx
    simp only [Set.mem_Icc] at hx
    rw [phi_eq,phi_eq,mul_left_comm,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hx.2 hz
    nlinarith only [sq_nonneg (x+z),h,hzh]
  rw [← Phi_sub,intervalIntegral.integral_const,smul_eq_mul] at hI
  have hl := (div_le_iff₀ (show 0 < 1+z by linarith only [hz])).mp
    (show _ ≤ Phi (-z) from gaussian_tail_lower hz)
  have he := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*Real.exp 3*h by positivity)
  have hExp : Real.exp 3 * Real.exp (-2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [show 2*Real.exp 3*h*(Real.exp (-2)*phi (-z))=
    2*h*(Real.exp 3*Real.exp (-2))*phi (-z) by ring,hExp] at he
  nlinarith only [hI,he]

end Window.Recover
