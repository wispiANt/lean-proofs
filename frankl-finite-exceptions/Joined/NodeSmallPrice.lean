module

public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_small_price (b J : ℕ) (hb : 0 < b) (hJ : 1 ≤ J)
    (P S A B C₁ D₀ θ L Z tail tilt R : ℝ) (hP : 1 ≤ P) (hS : 1 ≤ S)
    (hA : 0 ≤ A) (hc : 0 ≤ C₁) (hd : 0 ≤ D₀) (hl : 0 ≤ L)
    (hz : 0 ≤ Z) (ht : 0 ≤ tail) (hr : (b:ℝ) ≤ R) :
    let E := 6*(8*R^2+16*R*C₁)*(A*Real.exp (100*(B+1)+1)*D₀^θ) +
      12*R*A*Real.exp 1*(S/P) + 2*L*(2*(2*R*Z+tail)+tilt)
    (2*(((8*(b:ℝ)^2+16*b*C₁)*(A/P*Real.exp (100*(B+1)+1)*D₀^θ) +
        16*(b:ℝ)^2/(b:ℝ)^(J+1)*(A/P*Real.exp (B+1)))*(2*P+1) +
        2*b*(A/P*Real.exp 1)*(2*S+1)) + 2*L*(2*(2*b*Z+tail)+tilt)) ≤
      96*A*Real.exp (B+1)/(b:ℝ)^(J-1) + E := by
  intro E
  have hr' : 0 < R := lt_of_lt_of_le (by positivity) hr
  have h₁ : (8*(b:ℝ)^2+16*b*C₁)*(A/P*Real.exp (100*(B+1)+1)*D₀^θ)*(2*P+1) ≤
      3*(8*R^2+16*R*C₁)*(A*Real.exp (100*(B+1)+1)*D₀^θ) := by
    calc
      _ ≤ (8*R^2+16*R*C₁)*(A/P*Real.exp (100*(B+1)+1)*D₀^θ)*(3*P) := by gcongr;linarith
      _ = _ := by field_simp
  have h₂ : 16*(b:ℝ)^2/(b:ℝ)^(J+1)*(A/P*Real.exp (B+1))*(2*P+1) ≤
      48*A*Real.exp (B+1)/(b:ℝ)^(J-1) := by
    calc
      _ ≤ 16*(b:ℝ)^2/(b:ℝ)^(J+1)*(A/P*Real.exp (B+1))*(3*P) := by gcongr;linarith
      _ = _ := by rw [show J+1 = J-1+2 by omega,pow_add];field_simp;ring
  have h₃ : 2*b*(A/P*Real.exp 1)*(2*S+1) ≤ 6*R*A*Real.exp 1*(S/P) := by
    calc
      _ ≤ 2*R*(A/P*Real.exp 1)*(3*S) := by gcongr;linarith
      _ = _ := by field_simp;ring
  have h₄ : 2*L*(2*(2*b*Z+tail)+tilt) ≤ 2*L*(2*(2*R*Z+tail)+tilt) := by gcongr
  unfold E
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃,h₄]

end Window.Pairs
