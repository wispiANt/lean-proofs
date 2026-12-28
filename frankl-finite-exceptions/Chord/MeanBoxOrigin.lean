module

public import Chord.MeanBoxSeries

@[expose] public section

/-! Bounds for small a: k = r/(e^a-1) is at most 1/2, and (1/2-k)/a is
within a/8 of (1+θ)/6. -/

open Set MeasureTheory intervalIntegral

namespace Chord.AnalyticKernel.MeanBox

private theorem ii {f : ℝ → ℝ} (h : Continuous f) : IntervalIntegrable f volume 0 1 := h.intervalIntegrable _ _

/-- a/(e^a-1) -/
noncomputable def damp (a : ℝ) : ℝ := a*Real.exp (-a)/Y a
/-- r/(e^a-1) -/
noncomputable def excess (a u : ℝ) : ℝ := ratio a u*damp a

theorem Y_eq (a : ℝ) : Y a = a*I a := (mul_I a).symm

theorem I_pos {a : ℝ} (ha : 0 < a) : 0 < I a := by
  have := Y_pos ha; rw [Y_eq] at this; exact pos_of_mul_pos_right this ha.le

theorem exp_eq (x : ℝ) : Real.exp (-x) = 1-x+x^2*J x := by linear_combination mul_I x-x*mul_J x

theorem damp_eq {a : ℝ} (ha : 0 < a) : damp a = (I (-a))⁻¹ := by
  have h := (I_pos ha).ne'
  have e : Real.exp a*Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
  have e' := (Real.exp_pos a).ne'
  rw [damp,Y_eq,I_neg]; field_simp; linear_combination e

theorem I_neg_mono {a b : ℝ} (hab : a ≤ b) : I (-a) ≤ I (-b) :=
  integral_mono_on zero_le_one (ii (by fun_prop)) (ii (by fun_prop)) fun t ht =>
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hab ht.1])

theorem one_le_I_neg {a : ℝ} (ha : 0 ≤ a) : 1 ≤ I (-a) := by
  have h := I_neg_mono ha
  have : I (-0) = 1 := by unfold I; simp
  linarith

theorem damp_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : damp b ≤ damp a := by
  rw [damp_eq ha,damp_eq (ha.trans_le hab)]
  exact inv_anti₀ (one_pos.trans_le (one_le_I_neg ha.le)) (I_neg_mono hab)

theorem damp_le_one {a : ℝ} (ha : 0 < a) : damp a ≤ 1 := by
  rw [damp_eq ha]; exact inv_le_one_of_one_le₀ (one_le_I_neg ha.le)

theorem damp_pos {a : ℝ} (ha : 0 < a) : 0 < damp a :=
  div_pos (mul_pos ha (Real.exp_pos _)) (Y_pos ha)

theorem exp_le_I_sq (a : ℝ) : Real.exp (-a) ≤ I a^2 := by
  have h : 1 ≤ Real.exp (a/2)*I a := by
    have hi : ∫ t in (0 : ℝ)..1, (1+a*(1/2-t)) = 1 := by
      rw [intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop))]; simp
    have h' : ∫ t in (0 : ℝ)..1, (1+a*(1/2-t)) ≤ ∫ t in (0 : ℝ)..1, Real.exp (a/2)*Real.exp (-(a*t)) := by
      refine integral_mono_on zero_le_one (ii (by fun_prop)) (ii (by fun_prop)) fun t _ => ?_
      rw [← Real.exp_add]
      linarith [Real.add_one_le_exp (a/2+-(a*t))]
    rwa [hi,intervalIntegral.integral_const_mul] at h'
  have h₂ := one_le_pow₀ h (n := 2)
  have e : Real.exp (-a)*Real.exp (a/2)^2 = 1 := by rw [← Real.exp_nat_mul,← Real.exp_add]; ring_nf; simp
  nlinarith [mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (-a)).le]

theorem I_sq_le (a : ℝ) : I a^2*(1-a^2/4) ≤ Real.exp (-a) := by
  have h : I a ≤ (1+Real.exp (-a))/2 := by
    have hi : ∫ t in (0 : ℝ)..1, (1+t*(Real.exp (-a)-1)) = (1+Real.exp (-a))/2 := by
      rw [intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),intervalIntegral.integral_mul_const]
      simp; ring
    rw [← hi]
    refine integral_mono_on zero_le_one (ii (by fun_prop)) (ii (by fun_prop)) fun t ht => ?_
    have hc := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-a)) (sub_nonneg.mpr ht.2) ht.1 (by ring)
    simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at hc
    rw [show t*-a = -(a*t) by ring] at hc; linarith
  have h₂ := pow_le_pow_left₀ (I_nonneg a) h 2
  have e := mul_I a
  have : (a*I a)^2 = (1-Real.exp (-a))^2 := by rw [e]
  nlinarith

theorem J_ge {z : ℝ} (_hz : 0 ≤ z) : 1/2-z/6 ≤ J z := by
  have hi : ∫ t in (0 : ℝ)..1, (1-t)*(1-z*t) = 1/2-z/6 := by
    have e : ∀ t : ℝ, (1-t)*(1-z*t) = 1-(1+z)*t+z*t^2 := fun t => by ring
    simp only [e]
    rw [intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
      intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop)),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    simp; norm_num; ring
  rw [← hi]
  refine integral_mono_on zero_le_one (ii (by fun_prop)) (ii (by fun_prop)) fun t ht => ?_
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(z*t))]) (sub_nonneg.mpr ht.2)

private theorem poly_integral (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) :
    ∫ t in (0 : ℝ)..1, (c₀+c₁*t+c₂*t^2+c₃*t^3+c₄*t^4+c₅*t^5) = c₀+c₁/2+c₂/3+c₃/4+c₄/5+c₅/6 := by
  repeat rw [intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop))]
  have e : ∫ t in (0 : ℝ)..1, c₁*t = c₁/2 := by rw [intervalIntegral.integral_const_mul,integral_id]; ring
  simp only [e,intervalIntegral.integral_const_mul,integral_pow,intervalIntegral.integral_const]
  simp; norm_num; ring

theorem N₀_lower {a u : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hu : 0 ≤ u) (hu₁ : u ≤ 1) :
    a*(1/2-a/6-u/6) ≤ N₀ a u := by
  have hi := poly_integral 0 ((1-u)*a) (u*a-(1-u)*a^2/2) (-(u*a^2/2)) 0 0
  have h : ∫ t in (0 : ℝ)..1, (0+((1-u)*a)*t+(u*a-(1-u)*a^2/2)*t^2+(-(u*a^2/2))*t^3+0*t^4+0*t^5) ≤ N₀ a u := by
    refine integral_mono_on zero_le_one (ii (by fun_prop)) (ii (continuous_weight a u)) fun t ht => ?_
    have h₁ : 1-u*(1-t) ≤ Real.exp (-(u*(1-t))) := by linarith [Real.add_one_le_exp (-(u*(1-t)))]
    have h₀ : 0 ≤ 1-u*(1-t) := by nlinarith [ht.1,ht.2]
    have hz : 0 ≤ a*t := mul_nonneg ha ht.1
    have hz₁ : a*t ≤ 1 := by nlinarith [ht.1,ht.2]
    have h₂ : a*t-(a*t)^2/2 ≤ 1-Real.exp (-(a*t)) := by
      rw [exp_eq]; nlinarith [J_le_half hz,sq_nonneg (a*t)]
    calc _ = (1-u*(1-t))*(a*t-(a*t)^2/2) := by ring
      _ ≤ _ := mul_le_mul h₁ h₂ (by nlinarith) (Real.exp_pos _).le
  rw [hi] at h
  nlinarith [mul_nonneg hu (mul_nonneg ha ha)]

theorem N₀_upper {a u : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hu : 0 ≤ u) (hua : u ≤ a) :
    N₀ a u ≤ a*(1/2-a/6-u/6+a^2/8) := by
  have hi := poly_integral 0 (a*(1-u+u^2/2)) (a*(u-u^2)-a^2/2*(1-u+u^2/2))
    (a*u^2/2-a^2/2*(u-u^2)+a^3/6*(1-u+u^2/2)) (-(a^2*u^2/4)+a^3/6*(u-u^2)) (a^3*u^2/12)
  have h : N₀ a u ≤ ∫ t in (0 : ℝ)..1, (0+(a*(1-u+u^2/2))*t+(a*(u-u^2)-a^2/2*(1-u+u^2/2))*t^2+
      (a*u^2/2-a^2/2*(u-u^2)+a^3/6*(1-u+u^2/2))*t^3+(-(a^2*u^2/4)+a^3/6*(u-u^2))*t^4+(a^3*u^2/12)*t^5) := by
    refine integral_mono_on zero_le_one (ii (continuous_weight a u)) (ii (by fun_prop)) fun t ht => ?_
    have hp : 0 ≤ u*(1-t) := mul_nonneg hu (sub_nonneg.mpr ht.2)
    have hz : 0 ≤ a*t := mul_nonneg ha ht.1
    have h₁ : Real.exp (-(u*(1-t))) ≤ 1-u*(1-t)+(u*(1-t))^2/2 := by
      rw [exp_eq]; nlinarith [J_le_half hp,sq_nonneg (u*(1-t))]
    have h₂ : 1-Real.exp (-(a*t)) ≤ a*t-(a*t)^2/2+(a*t)^3/6 := by
      rw [exp_eq]; nlinarith [mul_le_mul_of_nonneg_left (J_ge hz) (sq_nonneg (a*t))]
    have h₃ : 0 ≤ 1-Real.exp (-(a*t)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz))
    calc _ ≤ (1-u*(1-t)+(u*(1-t))^2/2)*(a*t-(a*t)^2/2+(a*t)^3/6) :=
          mul_le_mul h₁ h₂ h₃ ((Real.exp_pos _).le.trans h₁)
      _ = _ := by ring
  rw [hi] at h
  refine h.trans ?_
  have hua' : u*a ≤ a^2 := by nlinarith
  have huu : u^2 ≤ a^2 := by nlinarith
  have h₁ : 0 ≤ u^2*a*(1-a) := mul_nonneg (by positivity) (sub_nonneg.mpr ha₁)
  have h₂ : 0 ≤ u*a^2 := by positivity
  have h₃ : 0 ≤ u^2*a := by positivity
  have key : 1/2-a/6-u/6+(a^2+u*a+u^2)/24-u*a^2/120-u^2*a/120+u^2*a^2/720 ≤ 1/2-a/6-u/6+a^2/8 := by nlinarith
  calc _ = a*(1/2-a/6-u/6+(a^2+u*a+u^2)/24-u*a^2/120-u^2*a/120+u^2*a^2/720) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key ha

theorem N₀_le_half {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) : N₀ a u ≤ a/2 := by
  have h := ratio_mono ha le_rfl hu
  rw [ratio,ratio,div_le_div_iff_of_pos_right (Y_pos ha)] at h
  have e : N₀ a 0 = a*J a := by
    have : I 0 = 1 := by unfold I; simp
    rw [N₀_eq,this]; simp; linarith [mul_J a]
  nlinarith [J_le_half ha.le]

theorem excess_eq {a : ℝ} (ha : 0 < a) (u : ℝ) : a*excess a u*I a^2 = N₀ a u*Real.exp (-a) := by
  have h := (I_pos ha).ne'
  rw [excess,ratio,damp,Y_eq]; field_simp

theorem excess_le {a : ℝ} (ha : 0 < a) (u : ℝ) : a*excess a u ≤ N₀ a u := by
  have h := excess_eq ha u
  have h₂ := mul_le_mul_of_nonneg_left (exp_le_I_sq a) (N₀_pos ha u).le
  exact le_of_mul_le_mul_right (h.trans_le h₂) (pow_pos (I_pos ha) 2)

theorem excess_le_half {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) : excess a u ≤ 1/2 := by
  have := (excess_le ha u).trans (N₀_le_half ha hu); nlinarith

theorem excess_nonneg {a : ℝ} (ha : 0 < a) (u : ℝ) : 0 ≤ excess a u :=
  mul_nonneg (ratio_pos ha u).le (damp_pos ha).le

theorem slope_bounds {a θ : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (1/2-excess a (θ*a))/a ∈ Icc ((1+θ)/6-a/8) ((1+θ)/6+a/8) := by
  have hu : 0 ≤ θ*a := mul_nonneg hθ.1 ha.le
  have hua : θ*a ≤ a := mul_le_of_le_one_left ha.le hθ.2
  constructor
  · rw [le_div_iff₀ ha]
    have h := (excess_le ha _).trans (N₀_upper ha.le ha₁ hu hua)
    have := le_of_mul_le_mul_left h ha
    linarith
  · rw [div_le_iff₀ ha]
    have h₁ := excess_eq ha (θ*a)
    have h₂ := mul_le_mul_of_nonneg_left (I_sq_le a) (N₀_pos ha (θ*a)).le
    have hI := pow_pos (I_pos ha) 2
    have h₃ : N₀ a (θ*a)*(1-a^2/4) ≤ a*excess a (θ*a) :=
      le_of_mul_le_mul_right (by linarith) hI
    have h₄ := N₀_lower ha.le ha₁ hu (hua.trans ha₁)
    have h₅ := N₀_le_half ha hu
    have h₆ : a*(1/2-a/6-θ*a/6-a^2/8) ≤ a*excess a (θ*a) := by
      nlinarith [mul_le_mul_of_nonneg_right h₅ (sq_nonneg a)]
    have := le_of_mul_le_mul_left h₆ ha
    linarith

theorem chord_le {a t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t*Y a ≤ 1-Real.exp (-(a*t)) := by
  have hc := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-a)) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at hc
  rw [show t*-a = -(a*t) by ring] at hc
  unfold Y; linarith

theorem ratio_ge {a : ℝ} (ha : 0 < a) (u : ℝ) : 1/2-u/6 ≤ ratio a u := by
  rw [ratio,le_div_iff₀ (Y_pos ha)]
  have hi := poly_integral 0 ((1-u)*Y a) (u*Y a) 0 0 0
  have h : ∫ t in (0 : ℝ)..1, (0+((1-u)*Y a)*t+(u*Y a)*t^2+0*t^3+0*t^4+0*t^5) ≤ N₀ a u := by
    refine integral_mono_on zero_le_one (ii (by fun_prop)) (ii (continuous_weight a u)) fun t ht => ?_
    have h₁ : 1-u*(1-t) ≤ Real.exp (-(u*(1-t))) := by linarith [Real.add_one_le_exp (-(u*(1-t)))]
    calc _ = (1-u*(1-t))*(t*Y a) := by ring
      _ ≤ _ := mul_le_mul h₁ (chord_le ht) (mul_nonneg ht.1 (Y_pos ha).le) (Real.exp_pos _).le
  rw [hi] at h; linarith

theorem moment_le {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (hu₁ : u ≤ 1/2) : moment a u ≤ 2/3+u/12 := by
  have hi₀ := poly_integral 0 (1-u) u 0 0 0
  have hi₁ := poly_integral 0 0 (1-u) u 0 0
  have e₀ : ∫ t in (0 : ℝ)..1, t*(1-u+u*t) = (1-u)/2+u/3 := by
    rw [← show (0 : ℝ)+(1-u)/2+u/3+0/4+0/5+0/6 = (1-u)/2+u/3 by ring,← hi₀]; congr 1; ext t; ring
  have e₁ : ∫ t in (0 : ℝ)..1, t*(t*(1-u+u*t)) = (1-u)/3+u/4 := by
    rw [← show (0 : ℝ)+0/2+(1-u)/3+u/4+0/5+0/6 = (1-u)/3+u/4 by ring,← hi₁]; congr 1; ext t; ring
  have h := mean_le_of_cross (f := weight a u) (h := fun t => t*(1-u+u*t)) (continuous_weight a u) (by fun_prop)
    (N₀_pos ha u) (by rw [e₀]; linarith) (fun t ht => weight_pos ha ht.1) (by
      intro s hs t ht hst
      have hd : s*(1-Real.exp (-(a*t))) ≤ t*(1-Real.exp (-(a*s))) := by
        rcases ht.1.eq_or_lt with rfl | ht₀
        · have : s = 0 := le_antisymm hst hs.1
          subst this; exact le_rfl
        have h := chord_le (a := a*t) (t := s/t) ⟨div_nonneg hs.1 ht₀.le,(div_le_one ht₀).mpr hst⟩
        rw [show a*t*(s/t) = a*s by field_simp,Y,div_mul_eq_mul_div,div_le_iff₀ ht₀] at h
        linarith
      have he : (1-u+u*s)*Real.exp (-(u*(1-t))) ≤ (1-u+u*t)*Real.exp (-(u*(1-s))) := by
        have e : Real.exp (-(u*(1-s))) = Real.exp (-(u*(1-t)))*Real.exp (-(u*(t-s))) := by
          rw [← Real.exp_add]; congr 1; ring
        have h₁ : 1-u*(t-s) ≤ Real.exp (-(u*(t-s))) := by linarith [Real.add_one_le_exp (-(u*(t-s)))]
        have hut : 0 ≤ 1-u+u*t := by nlinarith [ht.1]
        have h₂ : 1-u+u*s ≤ (1-u+u*t)*Real.exp (-(u*(t-s))) := by
          refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ hut)
          nlinarith [mul_nonneg (mul_nonneg hu (sub_nonneg.mpr hst)) (mul_nonneg hu (sub_nonneg.mpr ht.2))]
        rw [e]
        calc _ ≤ ((1-u+u*t)*Real.exp (-(u*(t-s))))*Real.exp (-(u*(1-t))) :=
              mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le
          _ = _ := by ring
      have n₁ : 0 ≤ 1-Real.exp (-(a*t)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le ht.1)))
      have h := mul_le_mul hd he (mul_nonneg (by nlinarith [hs.1]) (Real.exp_pos _).le)
        (mul_nonneg ht.1 (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le hs.1)))))
      unfold weight
      calc _ = _ := by ring
        _ ≤ _ := h
        _ = _ := by ring)
  change moment a u ≤ _ at h
  rw [e₀,e₁] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]; nlinarith

end Chord.AnalyticKernel.MeanBox
