module

public import Chord.RatioLogCurvature
public import Chord.ExpTaylorBounded

@[expose] public section

/-! The logarithmic density ratio at the common endpoint of the two
half-lines, with its removable factor divided out. -/

open Filter
open scoped Topology

namespace Chord

noncomputable def splitLeading (m : ℝ) := m*(1-m)/2

noncomputable def splitLinear (m : ℝ) := (1+m)/3

noncomputable def normalizedSplit (m s : ℝ) : ℝ :=
  if s = 0 then 1 else splitExponential m s/(splitLeading m*s^2)

private theorem splitExponential_taylor_error {m s : ℝ}
    (hm₀ : 0 ≤ m) (hm₁ : m ≤ 1) (hs : |s| ≤ 1) :
    |splitExponential m s-splitLeading m*s^2*(1+splitLinear m*s)| ≤
      2*(Real.exp 1/24)*|s|^4 := by
  let T (u : ℝ) := 1+u+u^2/2+u^3/6
  let C := Real.exp 1/24
  have hC : 0 ≤ C := div_nonneg (Real.exp_pos _).le (by norm_num)
  have hms : |m*s| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hm₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm₁).trans hs
  have h₁ : |Real.exp s-T s| ≤ C*|s|^4 := by
    have h := expTaylor_three_error_on_unit hs
    dsimp [T,C]
    simpa only [div_eq_mul_inv,mul_assoc,mul_comm (24 : ℝ)⁻¹] using h
  have h₂ : |Real.exp (m*s)-T (m*s)| ≤ C*|s|^4 := by
    have h : |Real.exp (m*s)-T (m*s)| ≤ C*|m*s|^4 := by
      have h := expTaylor_three_error_on_unit hms
      dsimp [T,C]
      simpa only [div_eq_mul_inv,mul_assoc,mul_comm (24 : ℝ)⁻¹] using h
    rw [abs_mul,abs_of_nonneg hm₀] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hm₀ (abs_nonneg _))
      (mul_le_of_le_one_left (abs_nonneg _) hm₁) _) hC)
  have h₁' : |m*(Real.exp s-T s)| ≤ C*|s|^4 := by
    rw [abs_mul,abs_of_nonneg hm₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm₁).trans h₁
  have he : splitExponential m s-splitLeading m*s^2*(1+splitLinear m*s) =
      m*(Real.exp s-T s)-(Real.exp (m*s)-T (m*s)) := by
    dsimp [splitExponential,splitLeading,splitLinear,T]
    ring
  rw [he]
  have h := (abs_sub _ _).trans (add_le_add h₁' h₂)
  convert h using 1
  ring

private theorem normalizedSplit_error {m s : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) (hs : |s| ≤ 1)
    (hs₀ : s ≠ 0) :
    |normalizedSplit m s-(1+splitLinear m*s)| ≤ (2*(Real.exp 1/24)/splitLeading m)*|s|^2 := by
  have hL : 0 < splitLeading m := div_pos (mul_pos hm₀ (sub_pos.mpr hm₁)) (by norm_num)
  have hP : 0 < splitLeading m*s^2 := mul_pos hL (sq_pos_of_ne_zero hs₀)
  have he : normalizedSplit m s-(1+splitLinear m*s) =
      (splitExponential m s-splitLeading m*s^2*(1+splitLinear m*s))/(splitLeading m*s^2) := by
    rw [normalizedSplit,ite_eq_right hs₀,sub_div]
    field_simp [hP.ne']
  rw [he,abs_div,abs_of_nonneg hP.le]
  apply (div_le_iff₀ hP).mpr
  have H := splitExponential_taylor_error hm₀.le hm₁.le hs
  have heq : (2*(Real.exp 1/24)/splitLeading m)*|s|^2*(splitLeading m*s^2) =
      2*(Real.exp 1/24)*|s|^4 := by
    conv_lhs => rw [← sq_abs s]
    field_simp [hL.ne']
  rwa [heq]

private theorem hasDerivAt_normalizedSplit_zero {m : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) :
    HasDerivAt (normalizedSplit m) (splitLinear m) 0 := by
  let C := 2*(Real.exp 1/24)/splitLeading m
  have hC : 0 < C := by
    have h : 0 < splitLeading m := div_pos (mul_pos hm₀ (sub_pos.mpr hm₁)) (by norm_num)
    positivity
  have h₀ : normalizedSplit m 0 = 1 := by simp [normalizedSplit]
  rw [hasDerivAt_iff_tendsto_slope]
  apply (tendsto_iff_dist_tendsto_zero).mpr
  have hT : Tendsto (fun s : ℝ => C*|s|) (𝓝[≠] 0) (𝓝 0) := by
    have h : Continuous (fun s : ℝ => C*|s|) := by fun_prop
    simpa only [abs_zero,mul_zero] using
      (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
    (Eventually.of_forall fun _ => dist_nonneg)
  have ha₀ : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < 1 :=
    continuous_abs.continuousAt (Iio_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
  have ha := ha₀.filter_mono (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  filter_upwards [ha,self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ)] with s hs hs₀
  have hs₁ : s ≠ 0 := hs₀
  rw [Real.dist_eq,slope_def_field,sub_zero,h₀,div_sub' hs₁,show normalizedSplit m s-1-
    s*splitLinear m = normalizedSplit m s-(1+splitLinear m*s) by ring,
    abs_div,div_le_iff₀ (abs_pos.mpr hs₁)]
  rw [mul_assoc,← pow_two]
  exact normalizedSplit_error hm₀ hm₁ hs.le hs₁

/-- The continuous extension of the centered logarithmic ratio to zero. -/
noncomputable def logSplitSkewAtZero (m s : ℝ) : ℝ :=
  Real.log (normalizedSplit m s)-Real.log (normalizedSplit m (-s))-(2/3)*(1+m)*s

theorem logSplitSkewAtZero_eq {m s : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) (hs : s ≠ 0) :
    logSplitSkewAtZero m s = logSplitSkew m s := by
  have hu := splitExponential_pos hm₀ hm₁ hs
  have hv := splitExponential_pos hm₀ hm₁ (neg_ne_zero.mpr hs)
  have hL : 0 < splitLeading m := div_pos (mul_pos hm₀ (sub_pos.mpr hm₁)) (by norm_num)
  have hP : 0 < splitLeading m*s^2 := mul_pos hL (sq_pos_of_ne_zero hs)
  unfold logSplitSkewAtZero logSplitSkew
  rw [normalizedSplit,normalizedSplit,ite_eq_right hs,ite_eq_right (neg_ne_zero.mpr hs),neg_sq,
    Real.log_div hu.ne' hP.ne',Real.log_div hv.ne' hP.ne']
  ring

theorem logSplitSkewAtZero_zero (m : ℝ) : logSplitSkewAtZero m 0 = 0 := by
  simp [logSplitSkewAtZero,normalizedSplit]

theorem hasDerivAt_logSplitSkewAtZero {m : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) :
    HasDerivAt (logSplitSkewAtZero m) 0 0 := by
  have h := hasDerivAt_normalizedSplit_zero hm₀ hm₁
  have h₀ : normalizedSplit m 0 ≠ 0 := by simp [normalizedSplit]
  have h₁ := h.log h₀
  have h₂ := (show HasDerivAt (fun s => Real.log (normalizedSplit m s))
      (splitLinear m/normalizedSplit m 0) (-(0 : ℝ)) by simpa only [neg_zero] using h₁).comp 0
        ((hasDerivAt_id (0 : ℝ)).neg)
  have h₃ := (hasDerivAt_id (0 : ℝ)).const_mul ((2/3)*(1+m))
  convert (h₁.sub h₂).sub h₃ using 1
  · rfl
  · simp [normalizedSplit,splitLinear]
    ring

end Chord
