module

public import Chord.MeanBoxOrigin

@[expose] public section

/-! Second-order bounds for the ratio and the excess when a ≤ 1/4 (s < 0, u = ma). -/

open Set MeasureTheory intervalIntegral

namespace Chord.AnalyticKernel.MeanBox

private theorem ii {f : ℝ → ℝ} (h : Continuous f) : IntervalIntegrable f volume 0 1 := h.intervalIntegrable _ _

private theorem poly7 (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ : ℝ) :
    ∫ t in (0 : ℝ)..1, (c₀+c₁*t+c₂*t^2+c₃*t^3+c₄*t^4+c₅*t^5+c₆*t^6+c₇*t^7) =
      c₀+c₁/2+c₂/3+c₃/4+c₄/5+c₅/6+c₆/7+c₇/8 := by
  repeat rw [intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop))]
  have e : ∫ t in (0 : ℝ)..1, c₁*t = c₁/2 := by rw [intervalIntegral.integral_const_mul,integral_id]; ring
  simp only [e,intervalIntegral.integral_const_mul,integral_pow,intervalIntegral.integral_const]
  simp; norm_num; ring

theorem exp_le₂ {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1-x+x^2/2 := by
  rw [exp_eq]; nlinarith [J_le_half hx,sq_nonneg x]
theorem le_exp₃ {x : ℝ} (hx : 0 ≤ x) : 1-x+x^2/2-x^3/6 ≤ Real.exp (-x) := by
  rw [exp_eq]; nlinarith [mul_le_mul_of_nonneg_left (J_ge hx) (sq_nonneg x)]

theorem J_le₂ {z : ℝ} (hz : 0 ≤ z) : J z ≤ 1/2-z/6+z^2/24 := by
  have e : ∀ t : ℝ, (1-t)*(1-z*t+(z*t)^2/2) = 1+(-1-z)*t+(z+z^2/2)*t^2+(-z^2/2)*t^3+0*t^4+0*t^5+0*t^6+0*t^7 := fun t => by ring
  have hi : ∫ t in (0 : ℝ)..1, (1-t)*(1-z*t+(z*t)^2/2) = 1/2-z/6+z^2/24 := by
    simp only [e]; rw [poly7]; ring
  rw [← hi]
  refine integral_mono_on zero_le_one (ii (by fun_prop)) (ii (by fun_prop)) fun t ht => ?_
  exact mul_le_mul_of_nonneg_left (exp_le₂ (mul_nonneg hz ht.1)) (sub_nonneg.mpr ht.2)

theorem J_ge₃ {z : ℝ} (hz : 0 ≤ z) : 1/2-z/6+z^2/24-z^3/120 ≤ J z := by
  have e : ∀ t : ℝ, (1-t)*(1-z*t+(z*t)^2/2-(z*t)^3/6) =
      1+(-1-z)*t+(z+z^2/2)*t^2+(-z^2/2-z^3/6)*t^3+(z^3/6)*t^4+0*t^5+0*t^6+0*t^7 := fun t => by ring
  have hi : ∫ t in (0 : ℝ)..1, (1-t)*(1-z*t+(z*t)^2/2-(z*t)^3/6) = 1/2-z/6+z^2/24-z^3/120 := by
    simp only [e]; rw [poly7]; ring
  rw [← hi]
  refine integral_mono_on zero_le_one (ii (by fun_prop)) (ii (by fun_prop)) fun t ht => ?_
  exact mul_le_mul_of_nonneg_left (le_exp₃ (mul_nonneg hz ht.1)) (sub_nonneg.mpr ht.2)

theorem exp_le₄ {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1-x+x^2/2-x^3/6+x^4/24 := by
  rw [exp_eq]; nlinarith [mul_le_mul_of_nonneg_left (J_le₂ hx) (sq_nonneg x)]

variable {a m : ℝ}

private theorem mon (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1/4) (hm₀ : 0 ≤ m) (hm₁ : m ≤ 1/2) (i j : ℕ) :
    0 ≤ a^i*m^j ∧ a^i*m^j ≤ (1/4)^i*(1/2)^j :=
  ⟨by positivity,mul_le_mul (pow_le_pow_left₀ ha₀ ha₁ i) (pow_le_pow_left₀ hm₀ hm₁ j) (by positivity) (by positivity)⟩

theorem N₀_low₂ (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1/4) (hm₀ : 0 ≤ m) (hm₁ : m ≤ 1/2) :
    a*(a^6*m^3/40320 - a^5*m^3/5040 - a^5*m^2/5040 + a^4*m^3/720 + a^4*m^2/720 + a^4*m/720 - a^3*m^3/120 - a^3*m^2/120 - a^3*m/120 - a^3/120 + a^2*m^2/24 + a^2*m/24 + a^2/24 - a*m/6 - a/6 + 1/2) ≤ N₀ a (m*a) := by
  have hu : 0 ≤ m*a := mul_nonneg hm₀ ha₀
  have hu₁ : m*a ≤ 1 := by nlinarith
  generalize hU : m*a = u at hu hu₁ ⊢
  have hi := poly7 (0) (-a*u^3/6 + a*u^2/2 - a*u + a) (a^2*u^3/12 - a^2*u^2/4 + a^2*u/2 - a^2/2 + a*u^3/2 - a*u^2 + a*u) (-a^3*u^3/36 + a^3*u^2/12 - a^3*u/6 + a^3/6 - a^2*u^3/4 + a^2*u^2/2 - a^2*u/2 - a*u^3/2 + a*u^2/2) (a^4*u^3/144 - a^4*u^2/48 + a^4*u/24 - a^4/24 + a^3*u^3/12 - a^3*u^2/6 + a^3*u/6 + a^2*u^3/4 - a^2*u^2/4 + a*u^3/6) (-a^4*u^3/48 + a^4*u^2/24 - a^4*u/24 - a^3*u^3/12 + a^3*u^2/12 - a^2*u^3/12) (a^4*u^3/48 - a^4*u^2/48 + a^3*u^3/36) (-a^4*u^3/144)
  refine le_trans (le_of_eq ?_) (integral_mono_on (f := fun t => (1-u*(1-t)+(u*(1-t))^2/2-(u*(1-t))^3/6)*
    (a*t-(a*t)^2/2+(a*t)^3/6-(a*t)^4/24)) zero_le_one (ii (by fun_prop)) (ii (continuous_weight a u)) fun t ht => ?_)
  · have e : ∀ t : ℝ, (1-u*(1-t)+(u*(1-t))^2/2-(u*(1-t))^3/6)*(a*t-(a*t)^2/2+(a*t)^3/6-(a*t)^4/24) = _ :=
      fun t => (by ring : _ = (0)+(-a*u^3/6 + a*u^2/2 - a*u + a)*t+(a^2*u^3/12 - a^2*u^2/4 + a^2*u/2 - a^2/2 + a*u^3/2 - a*u^2 + a*u)*t^2+(-a^3*u^3/36 + a^3*u^2/12 - a^3*u/6 + a^3/6 - a^2*u^3/4 + a^2*u^2/2 - a^2*u/2 - a*u^3/2 + a*u^2/2)*t^3+(a^4*u^3/144 - a^4*u^2/48 + a^4*u/24 - a^4/24 + a^3*u^3/12 - a^3*u^2/6 + a^3*u/6 + a^2*u^3/4 - a^2*u^2/4 + a*u^3/6)*t^4+(-a^4*u^3/48 + a^4*u^2/24 - a^4*u/24 - a^3*u^3/12 + a^3*u^2/12 - a^2*u^3/12)*t^5+(a^4*u^3/48 - a^4*u^2/48 + a^3*u^3/36)*t^6+(-a^4*u^3/144)*t^7)
    simp only [e]; rw [hi,← hU]; ring
  · have hx : 0 ≤ u*(1-t) := mul_nonneg hu (sub_nonneg.mpr ht.2)
    have hx₁ : u*(1-t) ≤ 1 := by nlinarith [ht.1,ht.2]
    have hz : 0 ≤ a*t := mul_nonneg ha₀ ht.1
    have hz₁ : a*t ≤ 1 := by nlinarith [ht.1,ht.2]
    have h₂ : a*t-(a*t)^2/2+(a*t)^3/6-(a*t)^4/24 ≤ 1-Real.exp (-(a*t)) := by linarith [exp_le₄ hz]
    refine mul_le_mul (le_exp₃ hx) h₂ ?_ (Real.exp_pos _).le
    generalize a*t = z at hz hz₁
    have h₁ : 0 ≤ z*(1-z/2) := mul_nonneg hz (by linarith)
    have h₃ : 0 ≤ z^3*(1-z/4) := mul_nonneg (by positivity) (by linarith)
    linarith

theorem N₀_up₂ (ha₀ : 0 ≤ a) (hm₀ : 0 ≤ m) :
    N₀ a (m*a) ≤ a*(a^4*m^2/720 - a^3*m^2/120 - a^3*m/120 + a^2*m^2/24 + a^2*m/24 + a^2/24 - a*m/6 - a/6 + 1/2) := by
  have hu : 0 ≤ m*a := mul_nonneg hm₀ ha₀
  generalize hU : m*a = u at hu ⊢
  have hi := poly7 (0) (a*u^2/2 - a*u + a) (-a^2*u^2/4 + a^2*u/2 - a^2/2 - a*u^2 + a*u) (a^3*u^2/12 - a^3*u/6 + a^3/6 + a^2*u^2/2 - a^2*u/2 + a*u^2/2) (-a^3*u^2/6 + a^3*u/6 - a^2*u^2/4) (a^3*u^2/12) (0) (0)
  refine (integral_mono_on (g := fun t => (1-u*(1-t)+(u*(1-t))^2/2)*(a*t-(a*t)^2/2+(a*t)^3/6)) zero_le_one
    (ii (continuous_weight a u)) (ii (by fun_prop)) fun t ht => ?_).trans (le_of_eq ?_)
  · have hx : 0 ≤ u*(1-t) := mul_nonneg hu (sub_nonneg.mpr ht.2)
    have hz : 0 ≤ a*t := mul_nonneg ha₀ ht.1
    exact mul_le_mul (exp_le₂ hx) (by linarith [le_exp₃ hz]) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)))
      ((Real.exp_pos _).le.trans (exp_le₂ hx))
  · have e : ∀ t : ℝ, (1-u*(1-t)+(u*(1-t))^2/2)*(a*t-(a*t)^2/2+(a*t)^3/6) = _ :=
      fun t => (by ring : _ = (0)+(a*u^2/2 - a*u + a)*t+(-a^2*u^2/4 + a^2*u/2 - a^2/2 - a*u^2 + a*u)*t^2+(a^3*u^2/12 - a^3*u/6 + a^3/6 + a^2*u^2/2 - a^2*u/2 + a*u^2/2)*t^3+(-a^3*u^2/6 + a^3*u/6 - a^2*u^2/4)*t^4+(a^3*u^2/12)*t^5+(0)*t^6+(0)*t^7)
    simp only [e]; rw [hi,← hU]; ring

theorem I_two (ha : 0 ≤ a) : 1-a/2+a^2/6-a^3/24 ≤ I a ∧ I a ≤ 1-a/2+a^2/6-a^3/24+a^4/120 := by
  have h := mul_J a
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (J_le₂ ha) ha]
  · nlinarith [mul_le_mul_of_nonneg_left (J_ge₃ ha) ha]

theorem ratio_taylor (ha : 0 < a) (ha₁ : a ≤ 1/4) (hm₀ : 0 ≤ m) (hm₁ : m ≤ 1/2) :
    1/2+a*(1/12-m/6)-a^2/40 ≤ ratio a (m*a) ∧ ratio a (m*a) ≤ 1/2+a*(1/12-m/6)+a^2/40 := by
  have ha₀ := ha.le
  obtain ⟨y₁,y₂⟩ := I_two ha₀
  have hY : 0 < a*I a := mul_pos ha (I_pos ha)
  have hl := N₀_low₂ ha₀ ha₁ hm₀ hm₁
  have hu := N₀_up₂ ha₀ hm₀
  have hR : 0 ≤ 1/2+a*(1/12-m/6)-a^2/40 := by nlinarith
  have hR' : 0 ≤ 1/2+a*(1/12-m/6)+a^2/40 := by nlinarith
  rw [ratio,Y_eq,le_div_iff₀ hY,div_le_iff₀ hY]
  constructor
  · refine le_trans ?_ hl
    rw [mul_left_comm]; refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left y₂ hR).trans ?_) ha₀
    have h : 0 ≤ a^2*(a^4*m^3/40320 + a^4/4800 - a^3*m^3/5040 - a^3*m^2/5040 + a^3*m/720 - a^3/576 + a^2*m^3/720 + a^2*m^2/720 - a^2*m/180 + a^2/288 - a*m^3/120 - a*m^2/120 + 7*a*m/360 - a/72 + m^2/24 - m/24 + 1/40) := mul_nonneg (sq_nonneg a) (by linarith [sq_nonneg (m-1/2),mon ha₀ ha₁ hm₀ hm₁ 4 3,mon ha₀ ha₁ hm₀ hm₁ 4 0,mon ha₀ ha₁ hm₀ hm₁ 3 3,mon ha₀ ha₁ hm₀ hm₁ 3 2,mon ha₀ ha₁ hm₀ hm₁ 3 1,mon ha₀ ha₁ hm₀ hm₁ 3 0,mon ha₀ ha₁ hm₀ hm₁ 2 3,mon ha₀ ha₁ hm₀ hm₁ 2 2,mon ha₀ ha₁ hm₀ hm₁ 2 1,mon ha₀ ha₁ hm₀ hm₁ 2 0,mon ha₀ ha₁ hm₀ hm₁ 1 3,mon ha₀ ha₁ hm₀ hm₁ 1 2,mon ha₀ ha₁ hm₀ hm₁ 1 1,mon ha₀ ha₁ hm₀ hm₁ 1 0,mon ha₀ ha₁ hm₀ hm₁ 0 2,mon ha₀ ha₁ hm₀ hm₁ 0 1])
    linarith
  · refine hu.trans ?_
    rw [mul_left_comm]; refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left y₁ hR')) ha₀
    have h : 0 ≤ a^2*(-a^3/960 - a^2*m^2/720 + a^2*m/144 + a^2/1440 + a*m^2/120 - 7*a*m/360 - 7*a/360 - m^2/24 + m/24 + 1/40) := mul_nonneg (sq_nonneg a) (by linarith [mon ha₀ ha₁ hm₀ hm₁ 3 0,mon ha₀ ha₁ hm₀ hm₁ 2 2,mon ha₀ ha₁ hm₀ hm₁ 2 1,mon ha₀ ha₁ hm₀ hm₁ 2 0,mon ha₀ ha₁ hm₀ hm₁ 1 2,mon ha₀ ha₁ hm₀ hm₁ 1 1,mon ha₀ ha₁ hm₀ hm₁ 1 0,mon ha₀ ha₁ hm₀ hm₁ 0 2,mon ha₀ ha₁ hm₀ hm₁ 0 1])
    linarith

theorem excess_taylor (ha : 0 < a) (ha₁ : a ≤ 1/4) (hm₀ : 0 ≤ m) (hm₁ : m ≤ 1/2) :
    1/2-a*(1+m)/6+a^2*(m*(1+m))/24-a^3/40 ≤ excess a (m*a) ∧
      excess a (m*a) ≤ 1/2-a*(1+m)/6+a^2*(m*(1+m))/24+a^3/40 := by
  have ha₀ := ha.le
  obtain ⟨y₁,y₂⟩ := I_two ha₀
  have hY : 0 < a*I a^2 := mul_pos ha (pow_pos (I_pos ha) 2)
  have he := excess_eq ha (m*a)
  have hl := N₀_low₂ ha₀ ha₁ hm₀ hm₁
  have hu := N₀_up₂ ha₀ hm₀
  have hN := (N₀_pos ha (m*a)).le
  have E₁ := le_exp₃ ha₀; have E₂ := exp_le₄ ha₀
  have hE : 0 ≤ 1-a+a^2/2-a^3/6 := by nlinarith [pow_le_pow_left₀ ha₀ ha₁ 3,sq_nonneg a]
  have hy₀ : 0 ≤ 1-a/2+a^2/6-a^3/24 := by nlinarith [pow_le_pow_left₀ ha₀ ha₁ 3,sq_nonneg a]
  have hK : 0 ≤ 1/2-a*(1+m)/6+a^2*(m*(1+m))/24-a^3/40 := by
    nlinarith [pow_le_pow_left₀ ha₀ ha₁ 3,mul_nonneg (sq_nonneg a) (mul_nonneg hm₀ (by linarith : 0 ≤ 1+m)),mul_nonneg ha₀ hm₀]
  have hK' : 0 ≤ 1/2-a*(1+m)/6+a^2*(m*(1+m))/24+a^3/40 := by linarith [pow_nonneg ha₀ 3]
  constructor
  · refine le_of_mul_le_mul_right ?_ hY
    rw [show excess a (m*a)*(a*I a^2) = N₀ a (m*a)*Real.exp (-a) by linarith]
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (I_pos ha).le y₂ 2) (mul_nonneg hK ha₀)
    have h₂ := mul_le_mul hl E₁ hE hN
    have h : 0 ≤ a*(a^3*(a^8/576000 - a^7*m^2/345600 - a^7*m/345600 - a^7/57600 - a^6*m^3/241920 + a^6*m^2/34560 + 7*a^6*m/172800 + 43*a^6/345600 + 11*a^5*m^3/241920 - 5*a^5*m^2/32256 - 7*a^5*m/23040 - 61*a^5/86400 - 43*a^4*m^3/120960 + a^4*m^2/1680 + 5*a^4*m/3456 + 281*a^4/86400 + 31*a^3*m^3/13440 - 79*a^3*m^2/60480 - a^3*m/192 - 187*a^3/17280 - 29*a^2*m^3/5040 - 23*a^2*m^2/10080 + 53*a^2*m/4320 + 25*a^2/864 + 7*a*m^3/720 + a*m^2/160 - 11*a*m/1440 - 19*a/360 - m^3/120 - m^2/120 + m/180 + 11/360)) := mul_nonneg ha₀ (mul_nonneg (by positivity) (by linarith [mon ha₀ ha₁ hm₀ hm₁ 8 0,mon ha₀ ha₁ hm₀ hm₁ 7 2,mon ha₀ ha₁ hm₀ hm₁ 7 1,mon ha₀ ha₁ hm₀ hm₁ 7 0,mon ha₀ ha₁ hm₀ hm₁ 6 3,mon ha₀ ha₁ hm₀ hm₁ 6 2,mon ha₀ ha₁ hm₀ hm₁ 6 1,mon ha₀ ha₁ hm₀ hm₁ 6 0,mon ha₀ ha₁ hm₀ hm₁ 5 3,mon ha₀ ha₁ hm₀ hm₁ 5 2,mon ha₀ ha₁ hm₀ hm₁ 5 1,mon ha₀ ha₁ hm₀ hm₁ 5 0,mon ha₀ ha₁ hm₀ hm₁ 4 3,mon ha₀ ha₁ hm₀ hm₁ 4 2,mon ha₀ ha₁ hm₀ hm₁ 4 1,mon ha₀ ha₁ hm₀ hm₁ 4 0,mon ha₀ ha₁ hm₀ hm₁ 3 3,mon ha₀ ha₁ hm₀ hm₁ 3 2,mon ha₀ ha₁ hm₀ hm₁ 3 1,mon ha₀ ha₁ hm₀ hm₁ 3 0,mon ha₀ ha₁ hm₀ hm₁ 2 3,mon ha₀ ha₁ hm₀ hm₁ 2 2,mon ha₀ ha₁ hm₀ hm₁ 2 1,mon ha₀ ha₁ hm₀ hm₁ 2 0,mon ha₀ ha₁ hm₀ hm₁ 1 3,mon ha₀ ha₁ hm₀ hm₁ 1 2,mon ha₀ ha₁ hm₀ hm₁ 1 1,mon ha₀ ha₁ hm₀ hm₁ 1 0,mon ha₀ ha₁ hm₀ hm₁ 0 3,mon ha₀ ha₁ hm₀ hm₁ 0 2,mon ha₀ ha₁ hm₀ hm₁ 0 1]))
    linarith
  · refine le_of_mul_le_mul_right ?_ hY
    rw [show excess a (m*a)*(a*I a^2) = N₀ a (m*a)*Real.exp (-a) by linarith]
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy₀ y₁ 2) (mul_nonneg hK' ha₀)
    have h₂ := mul_le_mul hu E₂ (Real.exp_pos _).le (hN.trans hu)
    have h : 0 ≤ a*(a^3*(a^6/23040 + a^5*m^2/69120 + a^5*m/13824 - a^5/2880 - a^4*m/1920 + 5*a^4/3456 - a^3*m^2/1080 + a^3*m/480 - 83*a^3/17280 + a^2*m^2/480 - 17*a^2*m/4320 + 43*a^2/4320 - a*m^2/160 + 13*a*m/1440 - 13*a/720 + m^2/120 - m/180 + 1/90)) := mul_nonneg ha₀ (mul_nonneg (by positivity) (by linarith [mon ha₀ ha₁ hm₀ hm₁ 6 0,mon ha₀ ha₁ hm₀ hm₁ 5 2,mon ha₀ ha₁ hm₀ hm₁ 5 1,mon ha₀ ha₁ hm₀ hm₁ 5 0,mon ha₀ ha₁ hm₀ hm₁ 4 1,mon ha₀ ha₁ hm₀ hm₁ 4 0,mon ha₀ ha₁ hm₀ hm₁ 3 2,mon ha₀ ha₁ hm₀ hm₁ 3 1,mon ha₀ ha₁ hm₀ hm₁ 3 0,mon ha₀ ha₁ hm₀ hm₁ 2 2,mon ha₀ ha₁ hm₀ hm₁ 2 1,mon ha₀ ha₁ hm₀ hm₁ 2 0,mon ha₀ ha₁ hm₀ hm₁ 1 2,mon ha₀ ha₁ hm₀ hm₁ 1 1,mon ha₀ ha₁ hm₀ hm₁ 1 0,mon ha₀ ha₁ hm₀ hm₁ 0 2,mon ha₀ ha₁ hm₀ hm₁ 0 1]))
    linarith

end Chord.AnalyticKernel.MeanBox
