module

public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_price_calibration (b d : ℕ) (S P C B κ t : ℝ)
    (hb : 128 ≤ b) (hP : 8 ≤ P) (hS : 1 ≤ S) (hC : 0 < C)
    (hB : B*S^2 ≤ P^2) (ht : 0 < t)
    (hu : 2*(16*S^2+8*C^2*Real.log P) ≤ κ*t^2)
    (hv : 8*(7*d:ℕ)*(16*S^2+8*C^2*Real.log P) ≤ t^2) :
    let R := 4*S^2
    let s := 1/(16*S^2)
    let w := 1/S
    let U := S*(4+4*Real.log P)
    let T := (b:ℝ)*(16*S^2+8*C^2*Real.log P)
    (b:ℝ)*R ≤ T/4 ∧ s*R ≤ 1/4 ∧ B/P^2+1/S^2 ≤ s*b/4 ∧
      2*Real.exp (w^2*R-w*U) = 2/P^4 ∧ 8*C^2*b*Real.log P ≤ T ∧
      2*T/((b:ℝ)*t^2) ≤ κ ∧ (b < 7*d → (b:ℝ)*(2*T/((b:ℝ)*t^2)) ≤ 1/4) := by
  intro R s w U T
  have hp : 0 < P := by linarith
  have hs : 0 < S := by linarith
  have hb' : (128:ℝ) ≤ b := by exact_mod_cast hb
  have hlog := Real.log_nonneg (show 1 ≤ P by linarith)
  have h₁ : 0 ≤ 8*C^2*b*Real.log P := by positivity
  have h₂ : 0 ≤ (b:ℝ)*S^2 := by positivity
  have h₃ : 2*T/((b:ℝ)*t^2) = 2*(16*S^2+8*C^2*Real.log P)/t^2 := by
    unfold T
    field_simp
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · unfold R T;linarith
  · unfold s R;field_simp;norm_num
  · have h₄ : B/P^2 ≤ 1/S^2 := by rw [div_le_div_iff₀ (by positivity) (by positivity)];linarith
    apply (add_le_add_left h₄ (1/S^2)).trans
    unfold s
    field_simp
    <;> linarith
  · have he : w^2*R-w*U = -(4*Real.log P) := by unfold w R U;field_simp;ring
    rw [he,Real.exp_neg,show 4*Real.log P = (↑(4:ℕ):ℝ)*Real.log P by norm_num,
      Real.exp_nat_mul,Real.exp_log hp,div_eq_mul_inv]
  · unfold T;linarith
  · rw [h₃,div_le_iff₀ (by positivity)];exact hu
  · intro h
    rw [h₃,← mul_div_assoc,div_le_iff₀ (by positivity)]
    have h₄ : (b:ℝ) ≤ ((7*d:ℕ):ℝ) := by exact_mod_cast h.le
    linarith [mul_le_mul_of_nonneg_right h₄ (show 0 ≤ 16*S^2+8*C^2*Real.log P by positivity)]

end Window.Pairs
