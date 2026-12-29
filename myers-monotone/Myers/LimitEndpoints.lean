module

public import Mathlib

@[expose] public section

/-! Third endpoint test. Monotonicity at the moving right endpoint,
including the extra argument added after the independent review. -/
namespace Myers.K7

theorem moving_ratio {s e c x y : ℚ} (hs : 2 ≤ s) (he : e ≤ 1)
    (hc : 0 < c) (hc' : c < 1) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ((2-c)*x+s-1)/(c*x+s-e) ≤ ((2-c)*y+s-1)/(c*y+s-e) := by
  have hy := hx.trans hxy
  have h₁ : 0 < c*x+s-e := by linarith [mul_nonneg hc.le hx]
  have h₂ : 0 < c*y+s-e := by linarith [mul_nonneg hc.le hy]
  have h₃ : 0 ≤ (2-c)*(s-e)-c*(s-1) := by
    nlinarith [mul_nonneg (show 0 ≤ 2-c by linarith) (show 0 ≤ 1-e by linarith),
      mul_nonneg (sub_nonneg.mpr hc'.le) (show 0 ≤ s-1 by linarith)]
  rw [div_le_div_iff₀ h₁ h₂]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) h₃]

def endpoint (s : ℕ) (e c x : ℚ) :=
  let l := (c*x-s-e)/2
  (s:ℚ)*l/((s+1+e)*(l+1)) * (((2-c)*x+s-1)/(c*x+s-e))^(s-1)

theorem endpoint_mono {s : ℕ} {e c x y : ℚ} (hs : 2 ≤ s) (he : 0 ≤ e) (he' : e ≤ 1)
    (hc : 0 < c) (hc' : c < 1) (hx : 0 ≤ x) (hxy : x ≤ y) (hl : s+e ≤ c*x) :
    endpoint s e c x ≤ endpoint s e c y := by
  have hs' : (2 : ℚ) ≤ s := by exact_mod_cast hs
  have h₁ : 0 ≤ (c*x-s-e)/2 := by linarith
  have h₂ : (c*x-s-e)/2 ≤ (c*y-s-e)/2 := by nlinarith
  have h₃ := h₁.trans h₂
  have hd : 0 < c*x+s-e := by linarith [mul_nonneg hc.le hx]
  have hn : 0 < (2-c)*x+s-1 := by nlinarith
  unfold endpoint
  dsimp only
  refine mul_le_mul ?_ (pow_le_pow_left₀ (div_nonneg hn.le hd.le)
    (moving_ratio hs' he' hc hc' hx hxy) _) (by positivity) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (show 0 ≤ (s:ℚ)*(s+1+e) by positivity) (sub_nonneg.mpr h₂)]
end Myers.K7
