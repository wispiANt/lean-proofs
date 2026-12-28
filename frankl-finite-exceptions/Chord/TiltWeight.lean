module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Chord

noncomputable def tiltWeight (a s : ℝ) : ℝ := Real.exp (a*s)/(Real.exp s-1)

theorem tiltWeight_pos {a s : ℝ} (hs : 0 < s) : 0 < tiltWeight a s :=
  div_pos (Real.exp_pos _) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs))

theorem hasDerivAt_tiltWeight {a s : ℝ} (hs : 0 < s) :
    HasDerivAt (tiltWeight a)
      (Real.exp (a*s)*(a*(Real.exp s-1)-Real.exp s)/(Real.exp s-1)^2) s := by
  have h₁ : HasDerivAt (fun t => Real.exp (a*t)) (Real.exp (a*s)*a) s :=
    by simpa using ((hasDerivAt_id s).const_mul a).exp
  have h₂ : HasDerivAt (fun t => Real.exp t-1) (Real.exp s) s :=
    (Real.hasDerivAt_exp s).sub_const _
  have h := h₁.div h₂ (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)).ne'
  convert h using 1
  · rfl
  · ring

theorem tiltWeight_derivative_neg {a s : ℝ} (ha : a ≤ 1) (hs : 0 < s) :
    Real.exp (a*s)*(a*(Real.exp s-1)-Real.exp s)/(Real.exp s-1)^2 < 0 := by
  have h : 0 < Real.exp s-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)
  have h₁ := mul_le_mul_of_nonneg_right ha h.le
  rw [one_mul] at h₁
  apply div_neg_of_neg_of_pos _ (pow_pos h 2)
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith only [h₁])

theorem tiltWeight_le_inv_mul_exp {a s : ℝ} (hs : 0 < s) :
    tiltWeight a s ≤ Real.exp (a*s)/s := by
  have h : s ≤ Real.exp s-1 := by linarith only [Real.add_one_le_exp s]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le hs h

theorem tiltWeight_positive_side {δ s : ℝ} (hs : 0 < s) :
    tiltWeight (1-δ) s = Real.exp (-δ*s)/(1-Real.exp (-s)) := by
  unfold tiltWeight
  have hexp : Real.exp (s-δ*s) = Real.exp s * Real.exp (-δ*s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [show (1-δ)*s = s-δ*s by ring, hexp, Real.exp_neg]
  have h : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs
  have hinv : (Real.exp s)⁻¹ < 1 := by
    rw [inv_lt_one₀ (Real.exp_pos _)]
    exact h
  field_simp [ne_of_gt (sub_pos.mpr h), ne_of_gt (sub_pos.mpr hinv), (Real.exp_pos s).ne']

end Chord
