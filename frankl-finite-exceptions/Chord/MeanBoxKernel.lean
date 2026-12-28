module

public import Chord.KernelIntegrationIdentity
public import Chord.ChordCurveMomentsIdentity
public import Chord.LowerEOriginIdentify

@[expose] public section

/-! Both half lines of the kernel are one family. For s = -a take θ = μ and for
s = a take θ = 1-μ, and put u = θa. The ratio and the normalized first
moment are monotone in a and in u. -/

open Set MeasureTheory intervalIntegral

namespace Chord.AnalyticKernel.MeanBox

noncomputable def weight (a u t : ℝ) : ℝ := Real.exp (-(u*(1-t)))*(1-Real.exp (-(a*t)))
noncomputable def N₀ (a u : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, weight a u t
noncomputable def N₁ (a u : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, t*weight a u t
noncomputable def Y (a : ℝ) : ℝ := 1-Real.exp (-a)
/-- |ϱ|/a -/
noncomputable def ratio (a u : ℝ) : ℝ := N₀ a u/Y a
/-- g₁/(s g) -/
noncomputable def moment (a u : ℝ) : ℝ := N₁ a u/N₀ a u

theorem continuous_weight (a u : ℝ) : Continuous (weight a u) := by unfold weight; fun_prop

theorem Y_pos {a : ℝ} (ha : 0 < a) : 0 < Y a :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))

theorem weight_nonneg {a u t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) : 0 ≤ weight a u t :=
  mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))

theorem weight_pos {a u t : ℝ} (ha : 0 < a) (ht : 0 < t) : 0 < weight a u t :=
  mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))

theorem N₀_pos {a : ℝ} (ha : 0 < a) (u : ℝ) : 0 < N₀ a u :=
  intervalIntegral_pos_of_pos_on ((continuous_weight a u).intervalIntegrable _ _)
    (fun _ ht => weight_pos ha ht.1) one_pos

theorem N₁_pos {a : ℝ} (ha : 0 < a) (u : ℝ) : 0 < N₁ a u :=
  intervalIntegral_pos_of_pos_on ((continuous_id.mul (continuous_weight a u)).intervalIntegrable _ _)
    (fun _ ht => mul_pos ht.1 (weight_pos ha ht.1)) one_pos

theorem ratio_pos {a : ℝ} (ha : 0 < a) (u : ℝ) : 0 < ratio a u := div_pos (N₀_pos ha u) (Y_pos ha)
theorem moment_pos {a : ℝ} (ha : 0 < a) (u : ℝ) : 0 < moment a u := div_pos (N₁_pos ha u) (N₀_pos ha u)

theorem moment_le_one {a : ℝ} (ha : 0 < a) (u : ℝ) : moment a u ≤ 1 := by
  refine (div_le_one (N₀_pos ha u)).mpr ?_
  refine integral_mono_on zero_le_one
    ((continuous_id.mul (continuous_weight a u)).intervalIntegrable _ _)
    ((continuous_weight a u).intervalIntegrable _ _) fun t ht => ?_
  exact mul_le_of_le_one_left (weight_nonneg ha.le ht.1) ht.2

/-! ### Identification -/

theorem g_neg (μ a : ℝ) : g μ (-a) = a*Real.exp (μ*a)*N₀ a (μ*a) := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (integrand μ) (-a)
  rw [mul_zero,mul_one] at h
  rw [g,← h,smul_eq_mul,N₀,mul_assoc,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  congr 1; ext t
  unfold integrand weight
  have e : Real.exp (-μ*(-a*t)) = Real.exp (μ*a)*Real.exp (-(μ*a*(1-t))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e,show -a*t = -(a*t) by ring]; ring

theorem g_pos_side (μ a : ℝ) : g μ a = a*Real.exp ((1-μ)*a)*N₀ a ((1-μ)*a) := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (integrand μ) a
  rw [mul_zero,mul_one] at h
  rw [g,← h,smul_eq_mul,N₀,mul_assoc,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  congr 1; ext t
  unfold integrand weight
  have e : Real.exp ((1-μ)*a)*Real.exp (-((1-μ)*a*(1-t))) = Real.exp (-μ*(a*t))*Real.exp (a*t) := by
    rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
  have e' : Real.exp (a*t)*Real.exp (-(a*t)) = 1 := by rw [← Real.exp_add]; simp
  linear_combination a*Real.exp (-μ*(a*t))*e' - a*(1-Real.exp (-(a*t)))*e

theorem g₁_neg (μ a : ℝ) : g₁ μ (-a) = -(a^2*Real.exp (μ*a)*N₁ a (μ*a)) := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun r => r*integrand μ r) (-a)
  rw [mul_zero,mul_one] at h
  rw [g₁,← h,smul_eq_mul,N₁,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_neg]
  congr 1; ext t
  unfold integrand weight
  have e : Real.exp (-μ*(-a*t)) = Real.exp (μ*a)*Real.exp (-(μ*a*(1-t))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e,show -a*t = -(a*t) by ring]; ring

theorem g₁_pos_side (μ a : ℝ) : g₁ μ a = a^2*Real.exp ((1-μ)*a)*N₁ a ((1-μ)*a) := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun r => r*integrand μ r) a
  rw [mul_zero,mul_one] at h
  rw [g₁,← h,smul_eq_mul,N₁,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  congr 1; ext t
  unfold integrand weight
  have e : Real.exp ((1-μ)*a)*Real.exp (-((1-μ)*a*(1-t))) = Real.exp (-μ*(a*t))*Real.exp (a*t) := by
    rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
  have e' : Real.exp (a*t)*Real.exp (-(a*t)) = 1 := by rw [← Real.exp_add]; simp
  linear_combination a^2*t*Real.exp (-μ*(a*t))*e' - a^2*t*(1-Real.exp (-(a*t)))*e

/-- θ = μ on the negative and 1-μ on the positive half line -/
noncomputable def tilt (pos : Bool) (μ : ℝ) : ℝ := if pos then 1-μ else μ

theorem kernelRatio_eq (pos : Bool) (μ : ℝ) {a : ℝ} (ha : 0 < a) :
    kernelRatio μ (if pos then a else -a) =
      (if pos then 1 else -1)*(a*ratio a (tilt pos μ*a)) := by
  have hY := (Y_pos ha).ne'
  cases pos
  · simp only [Bool.false_eq_true,ite_false,tilt,kernelRatio,ratio,g_neg]
    have e : integrand μ (-a) = -(Real.exp (μ*a)*Y a) := by
      unfold integrand Y; rw [show -μ * -a = μ*a by ring]; ring
    rw [e]; field_simp
  · simp only [ite_true,tilt,kernelRatio,ratio,g_pos_side]
    have e : integrand μ a = Real.exp ((1-μ)*a)*Y a := by
      unfold integrand Y
      rw [mul_sub,mul_sub,← Real.exp_add,← Real.exp_add,mul_one,mul_one]
      congr 2 <;> ring
    rw [e]; field_simp

theorem moment_eq (pos : Bool) (μ : ℝ) {a : ℝ} (ha : 0 < a) :
    let s := if pos then a else -a
    kernelMomentMean μ s/s = moment a (tilt pos μ*a) := by
  have h := fun u => (N₀_pos ha u).ne'
  cases pos
  · simp only [Bool.false_eq_true,ite_false,tilt,kernelMomentMean,moment,g_neg,g₁_neg]
    have := h (μ*a); field_simp
  · simp only [ite_true,tilt,kernelMomentMean,moment,g_pos_side,g₁_pos_side]
    have := h ((1-μ)*a); field_simp

theorem g_eq (pos : Bool) (μ a : ℝ) :
    g μ (if pos then a else -a) = a*Real.exp (tilt pos μ*a)*N₀ a (tilt pos μ*a) := by
  cases pos
  · simp only [Bool.false_eq_true,ite_false,tilt,g_neg]
  · simp only [ite_true,tilt,g_pos_side]

/-! ### Monotonicity -/

/-- (1-e^{-at})/(1-e^{-a}) increases in a. -/
theorem damp_cross {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : t ∈ Icc (0 : ℝ) 1) :
    (1-Real.exp (-(a*t)))*Y b ≤ (1-Real.exp (-(b*t)))*Y a := by
  let f (x : ℝ) := (1-Real.exp (-(x*t)))/Y x
  have hf : MonotoneOn f (Ici a) := by
    have hd : ∀ x ∈ Ici a, HasDerivAt f
        ((t*Real.exp (-(x*t))*Y x-(1-Real.exp (-(x*t)))*Real.exp (-x))/Y x^2) x := by
      intro x hx
      have h₁ : HasDerivAt (fun x => 1-Real.exp (-(x*t))) (t*Real.exp (-(x*t))) x := by
        have h : HasDerivAt (fun x : ℝ => -(x*t)) (-t) x := 
          (((hasDerivAt_id x).mul_const t).neg).congr_deriv (by ring)
        have := h.exp.const_sub 1
        convert this using 1; ring
      have h₂ : HasDerivAt Y (Real.exp (-x)) x := by
        have h : HasDerivAt (fun x : ℝ => -x) (-1) x := (hasDerivAt_id x).neg
        have := h.exp.const_sub 1
        change HasDerivAt (fun x => 1-Real.exp (-x)) _ x
        convert this using 1; ring
      exact h₁.div h₂ (Y_pos (ha.trans_le hx)).ne'
    refine monotoneOn_of_deriv_nonneg (convex_Ici a)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    refine div_nonneg ?_ (sq_nonneg _)
    -- concavity of x ↦ 1-e^{-x} in the form e^{xt} ≤ 1-t+t e^x
    have hc := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ x) (sub_nonneg.mpr ht.2) ht.1 (by ring)
    simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at hc
    have e₁ : Real.exp (-(x*t))*Real.exp (t*x) = 1 := by rw [← Real.exp_add]; ring_nf; simp
    have e₂ : Real.exp (-x)*Real.exp x = 1 := by rw [← Real.exp_add]; simp
    have hp := mul_nonneg (mul_pos (Real.exp_pos (-(x*t))) (Real.exp_pos (-x))).le (sub_nonneg.mpr hc)
    unfold Y
    linear_combination hp+(-Real.exp (-x))*e₁+t*Real.exp (-(x*t))*e₂
  have h := hf (mem_Ici.mpr le_rfl) hab hab
  exact (div_le_div_iff₀ (Y_pos ha) (Y_pos (ha.trans_le hab))).mp h

theorem ratio_mono {a b u v : ℝ} (ha : 0 < a) (hab : a ≤ b) (huv : v ≤ u) :
    ratio a u ≤ ratio b v := by
  have hb := ha.trans_le hab
  refine (div_le_div_iff₀ (Y_pos ha) (Y_pos hb)).mpr ?_
  unfold N₀
  rw [← intervalIntegral.integral_mul_const,← intervalIntegral.integral_mul_const]
  refine integral_mono_on zero_le_one
    (((continuous_weight a u).mul continuous_const).intervalIntegrable _ _)
    (((continuous_weight b v).mul continuous_const).intervalIntegrable _ _) fun t ht => ?_
  unfold weight
  have h := damp_cross ha hab ht
  have he : Real.exp (-(u*(1-t))) ≤ Real.exp (-(v*(1-t))) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right huv (sub_nonneg.mpr ht.2)))
  have hn : 0 ≤ (1-Real.exp (-(b*t)))*Y a := mul_nonneg
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by have := ht.1; nlinarith))) (Y_pos ha).le
  calc _ = Real.exp (-(u*(1-t)))*((1-Real.exp (-(a*t)))*Y b) := by ring
    _ ≤ Real.exp (-(u*(1-t)))*((1-Real.exp (-(b*t)))*Y a) := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ ≤ Real.exp (-(v*(1-t)))*((1-Real.exp (-(b*t)))*Y a) := mul_le_mul_of_nonneg_right he hn
    _ = _ := by ring

/-- Means are ordered when the quotient of the weights is monotone. -/
theorem mean_le_of_cross {f h : ℝ → ℝ} (hf : Continuous f) (hh : Continuous h)
    (hf₀ : 0 < ∫ t in (0 : ℝ)..1, f t) (hh₀ : 0 < ∫ t in (0 : ℝ)..1, h t)
    (hfp : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < f t)
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → h s*f t ≤ h t*f s) :
    (∫ t in (0 : ℝ)..1, t*f t)/(∫ t in (0 : ℝ)..1, f t) ≤
      (∫ t in (0 : ℝ)..1, t*h t)/(∫ t in (0 : ℝ)..1, h t) := by
  set F := ∫ t in (0 : ℝ)..1, f t
  set H := ∫ t in (0 : ℝ)..1, h t
  set F₁ := ∫ t in (0 : ℝ)..1, t*f t
  set H₁ := ∫ t in (0 : ℝ)..1, t*h t
  have ii {k : ℝ → ℝ} (hk : Continuous k) : IntervalIntegrable k volume 0 1 := hk.intervalIntegrable _ _
  have hF₁ : 0 < F₁ := intervalIntegral_pos_of_pos_on (ii (continuous_id.mul hf))
    (fun t ht => mul_pos ht.1 (hfp t ht)) one_pos
  have hF₁' : F₁ < F := by
    have : 0 < ∫ t in (0 : ℝ)..1, (f t-t*f t) := intervalIntegral_pos_of_pos_on
      (ii (hf.sub (continuous_id.mul hf)))
      (fun t ht => by have := mul_pos (sub_pos.mpr ht.2) (hfp t ht); linarith) one_pos
    have e : ∫ t in (0 : ℝ)..1, (f t-t*f t) = F-F₁ :=
      intervalIntegral.integral_sub (ii hf) (ii (continuous_id.mul hf))
    rw [e] at this
    exact sub_pos.mp this
  let c := F₁/F
  have hc₀ : c ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hF₁ hf₀,(div_lt_one hf₀).mpr hF₁'⟩
  have hcF : c*F = F₁ := div_mul_cancel₀ _ hf₀.ne'
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, (t-c)*(h c*f t) ≤ (t-c)*(f c*h t) := by
    intro t ht
    rcases le_total c t with h' | h'
    · exact mul_le_mul_of_nonneg_left (by linarith [hc c ⟨hc₀.1.le,hc₀.2.le⟩ t ht h']) (sub_nonneg.mpr h')
    · exact mul_le_mul_of_nonpos_left (by linarith [hc t ht c ⟨hc₀.1.le,hc₀.2.le⟩ h']) (sub_nonpos.mpr h')
  have hi : (∫ t in (0 : ℝ)..1, (t-c)*(h c*f t)) ≤ ∫ t in (0 : ℝ)..1, (t-c)*(f c*h t) :=
    integral_mono_on zero_le_one (ii ((continuous_id.sub continuous_const).mul (continuous_const.mul hf)))
    (ii ((continuous_id.sub continuous_const).mul (continuous_const.mul hh))) hpt
  have e {k : ℝ → ℝ} (hk : Continuous k) (q : ℝ) :
      ∫ t in (0 : ℝ)..1, (t-c)*(q*k t) = q*((∫ t in (0 : ℝ)..1, t*k t)-c*∫ t in (0 : ℝ)..1, k t) := by
    have e₁ : ∫ t in (0 : ℝ)..1, (t*k t-c*k t) =
        (∫ t in (0 : ℝ)..1, t*k t)-∫ t in (0 : ℝ)..1, c*k t :=
      intervalIntegral.integral_sub (ii (continuous_id.mul hk)) (ii (continuous_const.mul hk))
    rw [← intervalIntegral.integral_const_mul c,← e₁,← intervalIntegral.integral_const_mul]
    congr 1; ext t; ring
  rw [e hf,e hh] at hi
  change h c*(F₁-c*F) ≤ f c*(H₁-c*H) at hi
  rw [hcF,sub_self,mul_zero] at hi
  have := nonneg_of_mul_nonneg_right hi (hfp c hc₀)
  exact (le_div_iff₀ hh₀).mpr (sub_nonneg.mp this)

theorem moment_mono {a b u v : ℝ} (ha : 0 < a) (hab : a ≤ b) (huv : v ≤ u) :
    moment b v ≤ moment a u := by
  have hb := ha.trans_le hab
  refine mean_le_of_cross (continuous_weight b v) (continuous_weight a u) (N₀_pos hb v) (N₀_pos ha u)
    (fun t ht => weight_pos hb ht.1) ?_
  intro s hs t ht hst
  unfold weight
  have hd : (1-Real.exp (-(a*s)))*(1-Real.exp (-(b*t))) ≤ (1-Real.exp (-(a*t)))*(1-Real.exp (-(b*s))) := by
    rcases ht.1.eq_or_lt with rfl | ht₀
    · have : s = 0 := le_antisymm hst hs.1
      subst this; exact le_rfl
    have h := damp_cross (a := a*t) (b := b*t) (t := s/t) (mul_pos ha ht₀)
      (mul_le_mul_of_nonneg_right hab ht₀.le) ⟨div_nonneg hs.1 ht₀.le,(div_le_one ht₀).mpr hst⟩
    have e (x : ℝ) : x*t*(s/t) = x*s := by field_simp
    rw [e,e] at h
    unfold Y at h; linarith
  have he : Real.exp (-(u*(1-s)))*Real.exp (-(v*(1-t))) ≤ Real.exp (-(u*(1-t)))*Real.exp (-(v*(1-s))) := by
    rw [← Real.exp_add,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hst)])
  have n (x : ℝ) (hx : 0 < x) (y : ℝ) (hy : 0 ≤ y) : 0 ≤ 1-Real.exp (-(x*y)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have h := mul_le_mul he hd (mul_nonneg (n a ha s hs.1) (n b hb t ht.1))
    (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  calc _ = _ := by ring
    _ ≤ _ := h
    _ = _ := by ring

end Chord.AnalyticKernel.MeanBox
