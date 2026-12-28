module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Joined.Recover.Statements

@[expose] public section

open Finset

namespace Window.Recover

private theorem log_one_add_cubic {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1+x) ≤ x - x^2/2 + x^3/3 := by
  let F (y : ℝ) := y - y^2/2 + y^3/3 - Real.log (1+y)
  have hD (y : ℝ) (hy : y ∈ Set.Ici 0) :
      HasDerivAt F (1-y+y^2 - 1/(1+y)) y := by
    have yp : 0 < 1+y := by linarith [show 0 ≤ y from hy]
    have h := (((hasDerivAt_id y).sub ((hasDerivAt_id y).pow 2 |>.div_const 2)).add
      ((hasDerivAt_id y).pow 3 |>.div_const 3)).sub
        (((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)).log yp.ne')
    convert h using 1
    · ext z; rfl
    · norm_num [id]
  have hm : MonotoneOn F (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun y hy => (hD y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hD y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    intro y hy
    have hy' : 0 ≤ y := le_of_lt (by rwa [interior_Ici] at hy)
    have yp : 0 < 1+y := by linarith
    rw [(hD y (interior_subset hy)).deriv]
    have he : 1-y+y^2 - 1/(1+y) = y^3/(1+y) := by field_simp; ring
    rw [he]
    positivity
  have := hm (show 0 ∈ Set.Ici (0 : ℝ) by simp) hx hx
  have hzero : F 0 = 0 := by simp [F]
  rw [hzero] at this
  exact sub_nonneg.mp this

private theorem neg_log_one_sub_ge_cubic {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    x + x^2/2 + x^3/3 ≤ -Real.log (1-x) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (show |x| < 1 by rwa [abs_of_nonneg hx])
  have hh := h.summable.sum_le_tsum (range 3) (fun _ _ => by positivity)
  rw [h.tsum_eq] at hh
  norm_num [sum_range_succ] at hh ⊢
  exact hh

theorem log_one_sub_quadratic_error {x : ℝ} (hx : |x| ≤ 1/2) :
    |-Real.log (1-x) - (x + x^2/2)| ≤ 2 * |x|^3 := by
  have h := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by linarith) 2
  have h' : |-Real.log (1-x) - (x + x^2/2)| ≤ |x|^3 / (1-|x|) := by
    have he : -Real.log (1-x) - (x + x^2/2) = -((x + x^2/2) + Real.log (1-x)) := by ring
    rw [he, abs_neg]
    norm_num [sum_range_succ] at h ⊢
    exact h
  refine h'.trans ((div_le_iff₀ (by linarith)).2 ?_)
  nlinarith [mul_nonneg (show 0 ≤ |x|^3 by positivity) (show 0 ≤ 1-2*|x| by linarith)]

/-- Cancel the common central logarithm from the profile difference. -/
theorem hit_profile_gap {r : ℕ} (hr : 2 ≤ r) {x : ℝ}
    (hx : -1 < x) (hx' : x < (r : ℝ)-1) :
    hitLogProfile r 1 - hitLogProfile r (1+x) =
      -Real.log (1+x) - ((r : ℝ)-1)*Real.log (1-x/((r : ℝ)-1)) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hz : (0 : ℝ) < (r : ℝ)-1 := by linarith
  have hn : (0 : ℝ) < r := by linarith
  have hp : (0 : ℝ) < 1-1/(r : ℝ) := by rw [sub_pos,div_lt_one hn]; linarith
  have hp' : (0 : ℝ) < 1-x/((r : ℝ)-1) := by rw [sub_pos,div_lt_one hz]; exact hx'
  have he : (1 : ℝ) - (1+x)/r = (1-1/(r : ℝ))*(1-x/((r : ℝ)-1)) := by field_simp; ring
  rw [hitLogProfile, hitLogProfile, he, Real.log_mul hp.ne' hp'.ne', Real.log_one]
  ring

/-- Left-side quadratic lower bound of (10.1). -/
theorem hit_profile_left_lower {r : ℕ} (hr : 2 ≤ r) {a : ℝ}
    (ha : 0 ≤ a) (ha' : a < 1) :
    ((r : ℝ)/((r : ℝ)-1))/2 * a^2 ≤ hitLogProfile r 1 - hitLogProfile r (1-a) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  let k : ℝ := (r : ℝ)-1
  have hk : 1 ≤ k := by dsimp [k]; linarith
  have hk0 : 0 < k := by linarith
  have hgap := hit_profile_gap hr (x := -a) (by linarith) (show -a < k by linarith)
  rw [show (1:ℝ)-a = 1+(-a) by ring, hgap, neg_div, sub_neg_eq_add]
  change _ ≤ -Real.log (1 + -a) - k * Real.log (1+a/k)
  rw [← sub_eq_add_neg]
  have h₁ := neg_log_one_sub_ge_cubic ha ha'
  have h₂ := mul_le_mul_of_nonneg_left
    (log_one_add_cubic (show 0 ≤ a/k by positivity)) hk0.le
  have hk1 : 1 / k ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg (k-1)]
  have h₃ := mul_le_mul_of_nonneg_right hk1 (show 0 ≤ a^3/3 by positivity)
  have he : k*(a/k - (a/k)^2/2 + (a/k)^3/3) =
      a - a^2/(2*k) + a^3/3*(1/k^2) := by field_simp
  rw [he] at h₂
  have hcoef : (r : ℝ)/((r : ℝ)-1) / 2 * a^2 = a^2/2 + a^2/(2*k) := by
    change (r : ℝ)/k / 2 * _ = _
    have heR : (r : ℝ) = k+1 := by dsimp [k]; ring
    rw [heR]
    field_simp [hk0.ne']
  rw [hcoef]
  nlinarith only [h₁,h₂,h₃]

/-- The left-side approximation in (10.1), with an absolute cubic bound. -/
theorem hit_profile_left_error {r : ℕ} (hr : 2 ≤ r) {a : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) :
    |hitLogProfile r 1 - hitLogProfile r (1-a) -
      ((r : ℝ)/((r : ℝ)-1))/2*a^2| ≤ 4*a^3 := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  let k : ℝ := (r : ℝ)-1
  have hk : 1 ≤ k := by dsimp [k]; linarith
  have hk0 : 0 < k := by linarith
  have hgap := hit_profile_gap hr (x := -a) (by linarith) (show -a < k by linarith)
  rw [show (1:ℝ)-a = 1+(-a) by ring, hgap, ← sub_eq_add_neg]
  change |(-Real.log (1-a) - k*Real.log (1-(-a)/k)) - _| ≤ _
  have haK : a / k ≤ a := div_le_self ha hk
  have h₁ := log_one_sub_quadratic_error (x := a) (by simpa [abs_of_nonneg ha] using ha')
  have habs : |(-a)/k| = a/k := by rw [abs_div, abs_neg, abs_of_nonneg ha, abs_of_pos hk0]
  have h₂ := log_one_sub_quadratic_error (show |(-a)/k| ≤ 1/2 by rw [habs]; linarith)
  have hk1 : 1 / k ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg (k-1)]
  have hmul := mul_le_mul_of_nonneg_right h₂ hk0.le
  have hmul' : |(-Real.log (1-(-a)/k) - ((-a)/k + ((-a)/k)^2/2))*k| ≤ 2*(a/k)^3*k := by
    simpa only [abs_mul,abs_of_pos hk0,habs] using hmul
  have hErr : 2 * (a/k)^3*k = (2*a^3)*(1/k^2) := by field_simp
  rw [hErr] at hmul'
  have hbnd := hmul'.trans (by
    simpa using mul_le_mul_of_nonneg_left hk1 (show 0 ≤ 2*a^3 by positivity))
  have he :
      (-Real.log (1 - a) - k * Real.log (1-(-a)/k)) -
        ((r : ℝ)/((r : ℝ)-1))/2*a^2 =
      (-Real.log (1-a) - (a+a^2/2)) +
        ((-Real.log (1-(-a)/k) - ((-a)/k + ((-a)/k)^2/2))*k) := by
    change _ - ((r : ℝ)/k)/2*a^2 = _
    have heR : (r : ℝ) = k+1 := by dsimp [k]; ring
    rw [heR]
    field_simp [hk0.ne']; ring
  rw [he]
  exact (abs_add_le _ _).trans (by rw [abs_of_nonneg ha] at h₁; linarith)

theorem hit_profile_right_lower {r : ℕ} (hr : 2 ≤ r) {b : ℝ}
    (hb : 0 ≤ b) (hb' : b < (r : ℝ)-1) :
    b - Real.log (1+b) ≤ hitLogProfile r 1 - hitLogProfile r (1+b) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  let k : ℝ := (r : ℝ)-1
  have hk : 0 < k := by dsimp [k]; linarith
  have hp : 0 < 1-b/k := by rw [sub_pos,div_lt_one hk]; exact hb'
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hk.le
  rw [show 1 - b/k - 1 = -(b/k) by ring, mul_neg, mul_div_cancel₀ _ hk.ne'] at h
  rw [hit_profile_gap hr (by linarith) hb']
  change _ ≤ -Real.log (1+b) - k*Real.log (1-b/k)
  linarith

/-- Right-side quadratic upper bound of (10.1) with an absolute cubic constant. -/
theorem hit_profile_right_upper {r : ℕ} (hr : 3 ≤ r) {b : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1) :
    hitLogProfile r 1 - hitLogProfile r (1+b) ≤
      ((r : ℝ)/((r : ℝ)-1))/2*b^2 + 8*b^3/(r : ℝ)^2 := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  let k : ℝ := (r : ℝ)-1
  have hk : 2 ≤ k := by dsimp [k]; linarith
  have hk0 : 0 < k := by linarith
  have hbk : 0 ≤ b/k := by positivity
  have hbk' : b/k ≤ 1/2 := (div_le_iff₀ hk0).2 (by linarith)
  have hlog := log_one_sub_quadratic_error (show |b/k| ≤ 1/2 by rwa [abs_of_nonneg hbk])
  rw [abs_of_nonneg hbk] at hlog
  have h₁ := (le_abs_self (-Real.log (1-b/k) - (b/k+(b/k)^2/2))).trans hlog
  have h₂ := Real.le_log_one_add_of_nonneg hb
  have h₂' : b-b^2/2 ≤ Real.log (1+b) := by
    refine le_trans ((le_div_iff₀ (by linarith : 0 < b+2)).2 ?_) h₂
    nlinarith [show 0 ≤ b^3 by positivity]
  rw [hit_profile_gap (by omega : 2 ≤ r) (by linarith) (show b < k by linarith)]
  change -Real.log (1+b) - k*Real.log (1-b/k) ≤ _
  have hh := mul_le_mul_of_nonneg_left h₁ hk0.le
  have he : k*(-Real.log (1-b/k) - (b/k+(b/k)^2/2)) =
      -k*Real.log (1-b/k)-b-b^2/(2*k) := by field_simp; ring
  have he' : k*(2*(b/k)^3) = 2*b^3/k^2 := by field_simp
  rw [he,he'] at hh
  have hkR : (r : ℝ)/2 ≤ k := by dsimp [k]; linarith
  have hsq := pow_le_pow_left₀ (show 0 ≤ (r : ℝ)/2 by positivity) hkR 2
  have hcube : 2*b^3/k^2 ≤ 8*b^3/(r : ℝ)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hsq (show 0 ≤ 8*b^3 by positivity)]
  have hcoef : (r : ℝ)/((r : ℝ)-1) / 2 * b^2 = b^2/2 + b^2/(2*k) := by
    change (r : ℝ)/k / 2 * _ = _
    have heR : (r : ℝ) = k+1 := by dsimp [k]; ring
    rw [heR]
    field_simp [hk0.ne']
  rw [hcoef]
  linarith

/-- The left-side main-term separation used in Lemma 10.2. The cubic
right-side error is absorbed uniformly, even when the left displacement is
bounded away from zero. -/
theorem hit_profile_left_separation {r : ℕ} (hr : 3 ≤ r) {α β ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hrρ : 32/(r : ℝ)^2 ≤ ρ)
    (hα : 0 ≤ α) (hα' : α < 1) (hβ : 0 ≤ β) (hs : β ≤ (1-ρ)*α) :
    ρ/4*α^2 ≤ (hitLogProfile r 1 - hitLogProfile r (1-α)) -
      (hitLogProfile r 1 - hitLogProfile r (1+β)) := by
  let C : ℝ := (r : ℝ)/((r : ℝ)-1)
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hC : 1 ≤ C := by dsimp [C]; rw [le_div_iff₀ (by linarith)]; linarith
  have hβα : β ≤ α := by nlinarith only [hs,mul_nonneg hρ.le hα]
  have hβ' : β ≤ 1 := hβα.trans hα'.le
  have hβsq : β^2 ≤ (1-ρ)*α^2 := by
    have hh := mul_le_mul hs hβα hβ (mul_nonneg (sub_nonneg.mpr hρ') hα)
    nlinarith only [hh]
  have hcubic : β^3 ≤ α^2 := by
    have hh := mul_le_mul hβ' (pow_le_pow_left₀ hβ hβα 2) (by positivity : 0 ≤ β^2) (by norm_num : 0 ≤ (1 : ℝ))
    nlinarith only [hh]
  have herror : 8*β^3/(r : ℝ)^2 ≤ ρ/4*α^2 := by
    calc
      _ ≤ 8*α^2/(r : ℝ)^2 := by gcongr
      _ = (32/(r : ℝ)^2)/4*α^2 := by ring
      _ ≤ _ := by gcongr
  have hq : ρ/2*α^2 ≤ C/2*(α^2-β^2) := by
    have h1 : ρ*α^2 ≤ α^2-β^2 := by nlinarith only [hβsq]
    have h2 : ρ*α^2 ≤ C*(ρ*α^2) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ ρ*α^2)
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C by linarith)
    nlinarith only [h2,h3]
  have hl := hit_profile_left_lower (show 2 ≤ r by omega) hα hα'
  have hu := hit_profile_right_upper hr hβ hβ'
  change C/2*α^2 ≤ _ at hl
  change _ ≤ C/2*β^2 + _ at hu
  nlinarith only [hl,hu,herror,hq]

/-- The right-side main-term separation in the small-displacement range. -/
theorem hit_profile_right_separation_small {r : ℕ} (hr : 2 ≤ r) {α β ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hrρ : 1/((r : ℝ)-1) ≤ ρ/4)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hβ' : β ≤ ρ/32) (hs : α ≤ (1-ρ)*β) :
    ρ/8*β^2 ≤ (hitLogProfile r 1 - hitLogProfile r (1+β)) -
      (hitLogProfile r 1 - hitLogProfile r (1-α)) := by
  let C : ℝ := (r : ℝ)/((r : ℝ)-1)
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hC : C ≤ 1+ρ/4 := by
    have he : C = 1+1/((r : ℝ)-1) := by
      dsimp [C]
      field_simp [show (r : ℝ)-1 ≠ 0 by linarith]
      ring
    linarith only [he,hrρ]
  have hαβ : α ≤ β := by nlinarith only [hs,mul_nonneg hρ.le hβ]
  have hαhalf : α ≤ 1/2 := by linarith
  have hβr : β < (r : ℝ)-1 := by linarith
  have hαsq : α^2 ≤ (1-ρ)*β^2 := by
    have := mul_le_mul hs hαβ hα (mul_nonneg (sub_nonneg.mpr hρ') hβ)
    nlinarith only [this]
  have hcu : 4*α^3 ≤ ρ/8*α^2 := by
    have := mul_le_mul_of_nonneg_right (show 4*α ≤ ρ/8 by linarith) (sq_nonneg α)
    nlinarith only [this]
  have hcu' : β^3/3 ≤ ρ/96*β^2 := by
    have := mul_le_mul_of_nonneg_right hβ' (sq_nonneg β)
    nlinarith only [this]
  have hl := (hit_profile_right_lower hr hβ hβr)
  have hlog := log_one_add_cubic hβ
  have hu := (le_abs_self _).trans (hit_profile_left_error hr hα hαhalf)
  change hitLogProfile r 1 - hitLogProfile r (1-α) - C/2*α^2 ≤ 4*α^3 at hu
  have hbound : C/2*α^2 + 4*α^3 ≤ (1/2-ρ/4)*β^2 := by
    have h1 := mul_le_mul_of_nonneg_right hC (sq_nonneg α)
    have h2 := mul_le_mul_of_nonneg_left hαsq (show 0 ≤ 1/2+ρ/4 by positivity)
    have h3 : (1/2+ρ/4)*((1-ρ)*β^2) ≤ (1/2-ρ/4)*β^2 := by
      nlinarith only [mul_nonneg (sq_nonneg ρ) (sq_nonneg β)]
    nlinarith only [h1,h2.trans h3,hcu]
  nlinarith only [hl,hlog,hu,hcu',hbound,mul_nonneg hρ.le (sq_nonneg β)]

end Window.Recover
