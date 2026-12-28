module

public import Chord.MeanBoxCover

@[expose] public section

/-! Everything beyond a = 16. With r = |ϱ| the expression is bounded below by
an affine function of r, and r is at least its value at a = 16. -/

open Set MeasureTheory intervalIntegral

namespace Chord.AnalyticKernel.MeanBox

noncomputable def shifted (x ψ y : ℝ) : ℝ := Real.exp (-(ψ*y))*(1-Real.exp (-(x-y)))

theorem p_eq (x ψ : ℝ) : x*N₀ x (ψ*x) = ∫ y in (0 : ℝ)..x, shifted x ψ y := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (shifted x ψ) x
  rw [mul_zero,mul_one] at h
  have h₂ : ∫ t in (0 : ℝ)..1, weight x (ψ*x) (1-t) = ∫ t in (0 : ℝ)..1, shifted x ψ (x*t) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    change Real.exp (-(ψ*x*(1-(1-t))))*(1-Real.exp (-(x*(1-t)))) = Real.exp (-(ψ*(x*t)))*(1-Real.exp (-(x-x*t)))
    rw [show ψ*x*(1-(1-t)) = ψ*(x*t) by ring,show x*(1-t) = x-x*t by ring]
  have h₃ := (flip_unit (weight x (ψ*x))).symm.trans h₂
  rw [smul_eq_mul,← h₃] at h
  exact h

/-- p = a N₀ increases in a and decreases in θ. -/
theorem p_mono {a b θ φ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hθ : φ ≤ θ) :
    a*N₀ a (θ*a) ≤ b*N₀ b (φ*b) := by
  rw [p_eq,p_eq]
  have hc (x ψ : ℝ) : Continuous (shifted x ψ) := by unfold shifted; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals ((hc b φ).intervalIntegrable 0 a) ((hc b φ).intervalIntegrable a b)]
  have h₁ : ∫ y in (0 : ℝ)..a, shifted a θ y ≤ ∫ y in (0 : ℝ)..a, shifted b φ y := by
    refine integral_mono_on ha ((hc a θ).intervalIntegrable _ _) ((hc b φ).intervalIntegrable _ _) fun y hy => ?_
    refine mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hθ hy.1]))
      (sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1) ?_ (Real.exp_pos _).le
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hy.2]))
  have h₂ : 0 ≤ ∫ y in a..b, shifted b φ y :=
    intervalIntegral.integral_nonneg hab fun y hy => mul_nonneg (Real.exp_pos _).le
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hy.2])))
  linarith

theorem tilt_p_le {a u : ℝ} (hu : 0 ≤ u) : u*N₀ a u ≤ 1-Real.exp (-u) := by
  rw [← mul_I u]
  refine mul_le_mul_of_nonneg_left ?_ hu
  rw [← I_flip u]
  refine integral_mono_on zero_le_one ((continuous_weight a u).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ => Real.exp (-(u*(1-t)))).intervalIntegrable _ _) fun t ht => ?_
  exact mul_le_of_le_one_right (Real.exp_pos _).le (by linarith [Real.exp_pos (-(a*t))])

theorem half_le_moment {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) : 1/2 ≤ moment a u := by
  have h := mean_le_of_cross (f := fun _ => 1) (h := weight a u) continuous_const (continuous_weight a u)
    (by simp) (N₀_pos ha u) (fun _ _ => one_pos) (by
      intro s hs t ht hst
      rw [mul_one,mul_one]; unfold weight
      have h₁ : Real.exp (-(a*t)) ≤ Real.exp (-(a*s)) := Real.exp_le_exp.mpr (by nlinarith)
      have h₂ : Real.exp (-(a*s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) (by linarith) (by linarith) (Real.exp_pos _).le)
  have e : ∫ t in (0 : ℝ)..1, t*(1 : ℝ) = 1/2 := by simp
  rw [e,intervalIntegral.integral_const,sub_zero,one_smul,div_one] at h; exact h

theorem exp_neg_large {a : ℝ} (ha : 16 ≤ a) : Real.exp (-a) ≤ 1/2097152 := by
  have h₂ : (27/10 : ℝ)^16 ≤ Real.exp a := by
    refine le_trans ?_ (Real.exp_le_exp.mpr ha)
    rw [show (16 : ℝ) = (16 : ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 16
  have h₁ : (2097152 : ℝ) ≤ Real.exp a := le_trans (by norm_num) h₂
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h₁

/-- The affine lower bound in r, where `κ` bounds the coefficient of A. -/
theorem tail_real (lo pos : Bool) {a r k R W X f fp fn M V V₀ D A₀ A₁ β κ₀ r₀ : ℝ} (ha : 16 ≤ a) (hr : 0 ≤ r)
    (hf : f = fp-fn) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) (hk : 0 ≤ k) (hk₁ : k ≤ r/1048576)
    (hR : 1/2 ≤ R) (hR₁ : R ≤ 1) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hβ : 0 ≤ β)
    (hV₀ : 0 < V₀) (hV : V₀ ≤ V) (hD : 0 < D) (hX : 0 ≤ X) (hXr : X ≤ r/D) (hκ : κ₀*r ≤ V₀*X)
    (hW : V*X ≤ W) (hWβ : lo = pos → β ≤ 16*((A₀+16*A₁)*V₀) → (A₀+A₁*a)*(V*X)-β/a*X ≤ (A₀+A₁*a-β/a/V)*W)
    (hC : lo = pos → β ≤ 16*((A₀+16*A₁)*V₀)) (hr₀ : r₀ ≤ r) (hκ₀ : 0 ≤ κ₀+f) (h₁ : 1 ≤ (κ₀+f)*r₀)
    (h : 0 ≤ ((A₀+16*A₁)*(κ₀+f)+(if lo then fp/2-fn else fn/2-fp-1/1048576)-A₀/16-2*A₁-
      (if lo = pos then β/(16*D)+β/V₀*(fp+1/1048576)/16 else β/V₀*fn/16))*r-(A₀+16*A₁)-
        (if lo then 1 else -1)*M-(if lo = pos then 0 else β/V₀/32)) :
    0 ≤ (f*r+k)*(A₀+A₁*a+(if lo then 1 else -1)*R)-(if lo then 1 else -1)*M-(A₀+A₁*a)-A₀*(r/a)-2*A₁*r+
      ((A₀+A₁*a+(if lo = pos then -1 else 1)*(β/a/V))*W+(if lo = pos then -1 else 1)*(β/V*(f*(r/a)-(1/2-k)/a))) := by
  have ha₀ : 0 < a := by linarith
  have hV' : 0 < V := hV₀.trans_le hV
  have hA : A₀+16*A₁ ≤ A₀+A₁*a := by nlinarith
  have hAn : 0 ≤ A₀+16*A₁ := by positivity
  -- the terms with A
  have q₁ : 1 ≤ (κ₀+f)*r := h₁.trans (mul_le_mul_of_nonneg_left hr₀ hκ₀)
  have q₂ : (A₀+16*A₁)*((κ₀+f)*r-1) ≤ (A₀+A₁*a)*((κ₀+f)*r-1) := mul_le_mul_of_nonneg_right hA (by linarith)
  have hVX : κ₀*r ≤ V*X := hκ.trans (mul_le_mul_of_nonneg_right hV hX)
  have q₃ : (A₀+A₁*a)*(κ₀*r) ≤ (A₀+A₁*a)*(V*X) := mul_le_mul_of_nonneg_left hVX (hAn.trans hA)
  have q₄ : 0 ≤ (A₀+A₁*a)*k := mul_nonneg (hAn.trans hA) hk
  have hra : r/a ≤ r/16 := div_le_div_of_nonneg_left hr (by norm_num) ha
  have hra₀ : 0 ≤ r/a := div_nonneg hr ha₀.le
  have q₅ : A₀*(r/a) ≤ A₀*(r/16) := mul_le_mul_of_nonneg_left hra hA₀
  -- the terms with R
  have q₆ : (if lo then fp/2-fn else fn/2-fp-1/1048576)*r ≤ (f*r+k)*((if lo then 1 else -1)*R) := by
    have a₁ : fp*r*(1/2) ≤ fp*r*R := mul_le_mul_of_nonneg_left hR (mul_nonneg hfp hr)
    have a₂ : fp*r*R ≤ fp*r*1 := mul_le_mul_of_nonneg_left hR₁ (mul_nonneg hfp hr)
    have a₃ : fn*r*(1/2) ≤ fn*r*R := mul_le_mul_of_nonneg_left hR (mul_nonneg hfn hr)
    have a₄ : fn*r*R ≤ fn*r*1 := mul_le_mul_of_nonneg_left hR₁ (mul_nonneg hfn hr)
    have a₅ : 0 ≤ k*R := mul_nonneg hk (by linarith)
    have a₆ : k*R ≤ k*1 := mul_le_mul_of_nonneg_left hR₁ hk
    subst hf
    cases lo <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> linarith
  -- the terms with β
  have hβV : β/V ≤ β/V₀ := div_le_div_of_nonneg_left hβ hV₀ hV
  have hβ₀ : 0 ≤ β/V := div_nonneg hβ hV'.le
  have hβ₁ : 0 ≤ β/V₀ := div_nonneg hβ hV₀.le
  have hka : k/a ≤ r/1048576/16 := div_le_div₀ (div_nonneg hr (by norm_num)) hk₁ (by norm_num) ha
  have hka₀ : 0 ≤ k/a := div_nonneg hk ha₀.le
  have h2a : 1/2/a ≤ 1/2/16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha
  have h2a₀ : 0 ≤ 1/2/a := by positivity
  have ed : (1/2-k)/a = 1/2/a-k/a := sub_div _ _ _
  have p₁ := mul_nonneg hfp hra₀; have p₂ := mul_nonneg hfn hra₀
  have p₃ := mul_le_mul_of_nonneg_left hra hfp; have p₄ := mul_le_mul_of_nonneg_left hra hfn
  by_cases hs : lo = pos
  · simp only [hs,ite_true] at h ⊢
    have w := hWβ hs (hC hs)
    have a₁ : β/a*X ≤ β/16*(r/D) := mul_le_mul (div_le_div_of_nonneg_left hβ (by norm_num) ha) hXr hX (by positivity)
    have a₂ : f*(r/a)-(1/2-k)/a ≤ (fp+1/1048576)*(r/16) := by rw [ed,hf]; linarith
    have a₃ : 0 ≤ (fp+1/1048576)*(r/16) := by positivity
    have a₄ := mul_le_mul_of_nonneg_left a₂ hβ₀
    have a₅ := mul_le_mul_of_nonneg_right hβV a₃
    have e₁ : β/16*(r/D) = β/(16*D)*r := by field_simp
    have e₂ : A₀+A₁*a+(-1)*(β/a/V) = A₀+A₁*a-β/a/V := by ring
    rw [e₂]; rw [hs] at q₆; linarith
  · simp only [hs,ite_false] at h ⊢
    have a₁ : 0 ≤ β/a/V*W := mul_nonneg (by positivity) ((mul_nonneg hV'.le hX).trans hW)
    have a₂ : -(fn*(r/16)+1/32) ≤ f*(r/a)-(1/2-k)/a := by rw [ed,hf]; linarith
    have a₃ : 0 ≤ fn*(r/16)+1/32 := by positivity
    have a₄ := mul_le_mul_of_nonneg_left a₂ hβ₀
    have a₅ := mul_le_mul_of_nonneg_right hβV a₃
    have a₆ := mul_le_mul_of_nonneg_left hW (hAn.trans hA)
    linarith

end Chord.AnalyticKernel.MeanBox
