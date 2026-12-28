module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Chord

noncomputable def splitExponential (m s : ℝ) : ℝ :=
  1-m-Real.exp (m*s)+m*Real.exp s

noncomputable def splitExponentialSlope (m s : ℝ) : ℝ :=
  m*(Real.exp s-Real.exp (m*s))

theorem splitExponential_pos {m s : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) (hs : s ≠ 0) :
    0 < splitExponential m s := by
  have h := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ s)
    (Ne.symm hs) (sub_pos.mpr hm₁) hm₀ (sub_add_cancel 1 m)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at h
  unfold splitExponential
  linarith only [h]

theorem hasDerivAt_splitExponential (m s : ℝ) :
    HasDerivAt (splitExponential m) (splitExponentialSlope m s) s := by
  have h₁ := ((hasDerivAt_id s).const_mul m).exp
  have h₂ := (Real.hasDerivAt_exp s).const_mul m
  convert (h₁.const_sub (1-m)).add h₂ using 1
  · rfl
  · simp [splitExponentialSlope]
    ring

theorem hasDerivAt_splitExponentialSlope (m s : ℝ) :
    HasDerivAt (splitExponentialSlope m)
      (m*(Real.exp s-m*Real.exp (m*s))) s := by
  convert (((Real.hasDerivAt_exp s).sub ((hasDerivAt_id s).const_mul m).exp).const_mul m) using 1
  · rfl
  · simp only [id_eq]
    ring

theorem hasDerivAt_log_splitExponential {m s : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) (hs : s ≠ 0) :
    HasDerivAt (fun t => Real.log (splitExponential m t))
      (splitExponentialSlope m s / splitExponential m s) s :=
  (hasDerivAt_splitExponential m s).log (splitExponential_pos hm₀ hm₁ hs).ne'

theorem hasDerivAt_log_splitExponential_slope {m s : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hs : s ≠ 0) :
    HasDerivAt (fun t => splitExponentialSlope m t/splitExponential m t)
      (-(m*(1-m)*Real.exp ((1+m)*s)*splitExponential m (-s))/(splitExponential m s)^2) s := by
  have hpos := splitExponential_pos hm₀ hm₁ hs
  have h := (hasDerivAt_splitExponentialSlope m s).div
    (hasDerivAt_splitExponential m s) hpos.ne'
  convert h using 1
  have hexp : Real.exp ((1+m)*s) = Real.exp s*Real.exp (m*s) := by
    rw [add_mul,one_mul,Real.exp_add]
  rw [hexp]
  simp only [splitExponential,splitExponentialSlope,mul_neg,Real.exp_neg]
  field_simp
  ring

noncomputable def logSplitSkew (m s : ℝ) : ℝ :=
  Real.log (splitExponential m s)-Real.log (splitExponential m (-s))-(2/3)*(1+m)*s

noncomputable def logSplitSkewSlope (m s : ℝ) : ℝ :=
  splitExponentialSlope m s/splitExponential m s+
  splitExponentialSlope m (-s)/splitExponential m (-s)-(2/3)*(1+m)

theorem hasDerivAt_logSplitSkew {m s : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) (hs : s ≠ 0) :
    HasDerivAt (logSplitSkew m) (logSplitSkewSlope m s) s := by
  have h₁ := hasDerivAt_log_splitExponential hm₀ hm₁ hs
  have h₂ := (hasDerivAt_log_splitExponential hm₀ hm₁ (neg_ne_zero.mpr hs)).comp s
    ((hasDerivAt_id s).neg)
  have h₃ := (hasDerivAt_id s).const_mul ((2/3)*(1+m))
  convert (h₁.sub h₂).sub h₃ using 1
  · rfl
  · simp [logSplitSkewSlope]

noncomputable def logSplitSkewCurvature (m s : ℝ) : ℝ :=
  m*(1-m)*(Real.exp (-(1+m)*s)*splitExponential m s/(splitExponential m (-s))^2 -
    Real.exp ((1+m)*s)*splitExponential m (-s)/(splitExponential m s)^2)

theorem hasDerivAt_logSplitSkewSlope {m s : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) (hs : s ≠ 0) :
    HasDerivAt (logSplitSkewSlope m) (logSplitSkewCurvature m s) s := by
  have h₁ := hasDerivAt_log_splitExponential_slope hm₀ hm₁ hs
  have h₂ := (hasDerivAt_log_splitExponential_slope hm₀ hm₁ (neg_ne_zero.mpr hs)).comp s
    ((hasDerivAt_id s).neg)
  convert ((h₁.add h₂).sub_const ((2/3)*(1+m))) using 1
  · rfl
  · unfold logSplitSkewCurvature
    simp only [mul_one, ← neg_mul, mul_neg, div_eq_mul_inv]
    ring

theorem logSplitSkewCurvature_pos_iff {m s : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) (hs : s ≠ 0) :
    0 < logSplitSkewCurvature m s ↔ 0 < logSplitSkew m s := by
  let M := splitExponential m s
  let N := splitExponential m (-s)
  let T := (1+m)*s
  have hM : 0 < M := splitExponential_pos hm₀ hm₁ hs
  have hN : 0 < N := splitExponential_pos hm₀ hm₁ (neg_ne_zero.mpr hs)
  have hA : 0 < m*(1-m) := mul_pos hm₀ (sub_pos.mpr hm₁)
  unfold logSplitSkewCurvature logSplitSkew
  change 0 < m*(1-m)*(Real.exp (-(1+m)*s)*M/N^2-Real.exp T*N/M^2) ↔
    0 < Real.log M-Real.log N-(2/3)*(1+m)*s
  rw [neg_mul, mul_pos_iff_of_pos_left hA,sub_pos,div_lt_div_iff₀ (pow_pos hM _) (pow_pos hN _)]
  have hL : 0 < Real.exp T*N*N^2 := by positivity
  have hR : 0 < Real.exp (-T)*M*M^2 := by positivity
  rw [← Real.log_lt_log_iff hL hR]
  rw [Real.log_mul (mul_pos (Real.exp_pos _) hN).ne' (pow_pos hN _).ne',
    Real.log_mul (mul_pos (Real.exp_pos _) hM).ne' (pow_pos hM _).ne',
    Real.log_mul (Real.exp_pos _).ne' hN.ne',Real.log_mul (Real.exp_pos _).ne' hM.ne',
    Real.log_exp,Real.log_exp,Real.log_pow,Real.log_pow]
  dsimp only [T]
  push_cast
  constructor <;> intro h <;> nlinarith only [h]

end Chord
