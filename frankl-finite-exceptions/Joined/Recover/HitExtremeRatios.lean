module

public import Joined.Recover.HitRatioBounds
public import Joined.Recover.HitTail

@[expose] public section

namespace Window.Recover

/-- Within a quarter of the central mean, the log profile loses at most
one half. -/
theorem hit_profile_near_center {r : ℕ} (hr : 3 ≤ r) {x : ℝ} (hx : |x| ≤ 1/4) :
    hitLogProfile r 1 - hitLogProfile r (1+x) ≤ 1/2 := by
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hC : (r : ℝ)/((r : ℝ)-1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hrSq : (9 : ℝ) ≤ (r : ℝ)^2 := by
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (3 : ℝ)) hrR 2
    norm_num at h
    exact h
  by_cases hp : 0 ≤ x
  · rw [abs_of_nonneg hp] at hx
    have hh := hit_profile_right_upper hr hp (by linarith)
    have hx₂ := pow_le_pow_left₀ hp hx 2
    have hx₃ := pow_le_pow_left₀ hp hx 3
    have h₁ := mul_le_mul_of_nonneg_right hC (sq_nonneg x)
    have h₂ : 8*x^3/(r : ℝ)^2 ≤ (8*(1/4 : ℝ)^3)/9 :=
      div_le_div₀ (by positivity) (by linarith only [hx₃]) (by norm_num) hrSq
    nlinarith only [hh,hx₂,h₁,h₂]
  · have hn : 0 ≤ -x := by linarith
    rw [abs_of_nonpos (by linarith : x ≤ 0)] at hx
    have hh := (le_abs_self _).trans (hit_profile_left_error (show 2 ≤ r by omega)
      hn (show -x ≤ 1/2 by linarith))
    have hx₂ := pow_le_pow_left₀ hn hx 2
    have hx₃ := pow_le_pow_left₀ hn hx 3
    have h₁ := mul_le_mul_of_nonneg_right hC (sq_nonneg (-x))
    rw [sub_neg_eq_add] at hh
    nlinarith only [hh,hx₂,hx₃,h₁]

/-- The central hit probability is bounded below as soon as the explicit
sampling error is at most one half. -/
theorem hit_near_center_lower {N L r : ℕ} {x : ℝ} (hr : 3 ≤ r) (hx : |x| ≤ 1/4)
    (hp : 0 < oneHit N L r)
    (he : |Real.log (oneHit N L r) - hitLogProfile r (1+x)| ≤ 1/2) :
    Real.exp (-2 : ℝ) ≤ oneHit N L r := by
  have h₁ := hit_log_center_lower (show 2 ≤ r by omega)
  have h₂ := hit_profile_near_center hr hx
  have h₃ := (neg_le_abs (Real.log (oneHit N L r)-hitLogProfile r (1+x))).trans he
  have hl : -(2 : ℝ) ≤ Real.log (oneHit N L r) := by linarith only [h₁,h₂,h₃]
  simpa only [Real.exp_log hp] using Real.exp_le_exp.mpr hl

/-- When the left hit mean is very small, Markov's inequality alone gives
a contraction in the reflected direction. -/
theorem hit_small_mean_reverse {N₁ L₁ N₂ L₂ r : ℕ}
    (hN : r ≤ N₁) (hL : L₁ ≤ N₁)
    (hμ : hitMean N₁ L₁ r ≤ Real.exp (-3 : ℝ))
    (hcentral : Real.exp (-2 : ℝ) ≤ oneHit N₂ L₂ r) :
    oneHit N₁ L₁ r ≤ Real.exp (-1 : ℝ)*oneHit N₂ L₂ r := by
  calc
    _ ≤ hitMean N₁ L₁ r := avoidance_markov N₁ L₁ r hN hL
    _ ≤ _ := hμ
    _ = Real.exp (-1 : ℝ)*Real.exp (-2 : ℝ) := by rw [← Real.exp_add]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hcentral (Real.exp_pos _).le

/-- The far-right branch uses the one-hit tail, independent of the
logarithmic approximation. -/
theorem hit_large_mean_forward {N₁ L₁ N₂ L₂ r : ℕ} (hN : r ≤ N₂) (hL : L₂ ≤ N₂)
    (hμ : 11 ≤ hitMean N₂ L₂ r)
    (hcentral : Real.exp (-2 : ℝ) ≤ oneHit N₁ L₁ r) :
    oneHit N₂ L₂ r ≤ Real.exp (-2 : ℝ)*oneHit N₁ L₁ r := by
  let μ := hitMean N₂ L₂ r
  change 11 ≤ μ at hμ
  have hp : 0 < 2*μ := by linarith
  have h₁ : 4 ≤ (μ-1)^2/(2*μ) := by
    rw [le_div_iff₀ hp]
    nlinarith only [sq_nonneg (μ-11),hμ]
  have ht := avoidance_tail N₂ L₂ r hN hL (show 1 ≤ μ by linarith)
  change oneHit N₂ L₂ r ≤ Real.exp (-((μ-1)^2/(((2 : ℕ) : ℝ)*μ))) at ht
  norm_num only [Nat.cast_ofNat] at ht
  calc
    _ ≤ _ := ht
    _ ≤ Real.exp (-4 : ℝ) := Real.exp_le_exp.mpr (by linarith only [h₁])
    _ = Real.exp (-2 : ℝ)*Real.exp (-2 : ℝ) := by rw [← Real.exp_add]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hcentral (Real.exp_pos _).le

end Window.Recover
