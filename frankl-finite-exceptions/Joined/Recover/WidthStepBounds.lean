module

public import Joined.Recover.HitExtremeRatios

@[expose] public section

namespace Window.Recover

/-- In the left tail the profile gap absorbs the error of the two
one-hit approximations, giving the reverse contraction. -/
theorem width_left_log_step {r : ℕ} (hr : 3 ≤ r) {α β ρ v p₁ p₂ E : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hrρ : 32/(r : ℝ)^2 ≤ ρ)
    (hα : 0 ≤ α) (hα' : α < 1) (hβ : 0 ≤ β)
    (hv : 0 ≤ v) (hvα : v ≤ α) (hβa : β ≤ (1-ρ)*α)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (herr : |Real.log (p₂/p₁) - ((hitLogProfile r 1-hitLogProfile r (1-α)) -
      (hitLogProfile r 1-hitLogProfile r (1+β)))| ≤ E)
    (hE : E ≤ ρ/8*α^2) :
    p₁ ≤ Real.exp (-(ρ/8*v^2))*p₂ := by
  have h := hit_profile_left_separation hr hρ hρ' hrρ hα hα' hβ hβa
  have h' := (neg_le_abs (Real.log (p₂/p₁) - ((hitLogProfile r 1-hitLogProfile r (1-α)) -
    (hitLogProfile r 1-hitLogProfile r (1+β))))).trans herr
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hvα 2)
    (show 0 ≤ ρ/8 by positivity)
  exact hit_ratio_reverse hp₁ hp₂ (by linarith only [h,h',hE,hh])

/-- The small-displacement part of the right tail. -/
theorem width_right_log_step_small {r : ℕ} (hr : 2 ≤ r) {α β ρ v p₁ p₂ E : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hrρ : 1/((r : ℝ)-1) ≤ ρ/4)
    (hα : 0 ≤ α) (hv : 0 ≤ v) (hvβ : v ≤ β) (hβ : β ≤ ρ/32)
    (hαb : α ≤ (1-ρ)*β) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (herr : |Real.log (p₂/p₁) - ((hitLogProfile r 1-hitLogProfile r (1-α)) -
      (hitLogProfile r 1-hitLogProfile r (1+β)))| ≤ E)
    (hE : E ≤ ρ/16*β^2) :
    p₂ ≤ Real.exp (-(ρ/16*v^2))*p₁ := by
  have h := hit_profile_right_separation_small hr hρ hρ' hrρ hα (hv.trans hvβ) hβ hαb
  have h' := (le_abs_self (Real.log (p₂/p₁) - ((hitLogProfile r 1-hitLogProfile r (1-α)) -
    (hitLogProfile r 1-hitLogProfile r (1+β))))).trans herr
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hvβ 2)
    (show 0 ≤ ρ/16 by positivity)
  exact hit_ratio_forward hp₁ hp₂ (by linarith only [h,h',hE,hh])

/-- For right displacements above a fixed positive threshold and at most
ten, the profile gap gives a fixed contraction. -/
theorem width_right_log_step_medium {r : ℕ} (hr : 2 ≤ r) {α β u p₁ p₂ E : ℝ}
    (hu : 0 < u) (huβ : u ≤ β) (hβ' : β < (r : ℝ)-1)
    (hα : 0 ≤ α) (hα' : α ≤ 1/2)
    (htiny : ((r : ℝ)/((r : ℝ)-1))/2*α^2+4*α^3 ≤ (u-Real.log (1+u))/2)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (herr : |Real.log (p₂/p₁) - ((hitLogProfile r 1-hitLogProfile r (1-α)) -
      (hitLogProfile r 1-hitLogProfile r (1+β)))| ≤ E)
    (hE : E ≤ (u-Real.log (1+u))/4) :
    p₂ ≤ Real.exp (-((u-Real.log (1+u))/4))*p₁ := by
  have h := hit_profile_right_separation_medium hr hu huβ hβ' hα hα' htiny
  have h' := (le_abs_self (Real.log (p₂/p₁) - ((hitLogProfile r 1-hitLogProfile r (1-α)) -
    (hitLogProfile r 1-hitLogProfile r (1+β))))).trans herr
  exact hit_ratio_forward hp₁ hp₂ (by linarith only [h,h',hE])

end Window.Recover
