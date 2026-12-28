module

public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_price_powers (P κ θ A B : ℝ) (d : ℕ)
    (hd : 1 ≤ d) (hk : 16 ≤ (d:ℝ)*κ) (hP : 8 ≤ P)
    (hlog : 2*d ≤ Real.log P) (hθ : θ ≤ 1/4)
    (hA : A*Real.exp (100*(B+1)+1) ≤ Real.exp (Real.log P/4)) :
    let X := Real.exp (Real.log P/d)
    let D := Real.exp (-(Real.log P)/2)
    4 ≤ X ∧ P = X^d ∧ D^(κ/2) ≤ (1/X^2)^2 ∧
      A/P*Real.exp (100*(B+1)+1) ≤ D^(1+θ) := by
  intro X D
  have hd' : 0 < (d:ℝ) := by positivity
  have hp : 0 < P := by linarith
  have hl : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  refine ⟨?_,?_,?_,?_⟩
  · have hx : 2 ≤ Real.log P/d := (le_div_iff₀ hd').mpr hlog
    have hh := Real.exp_le_exp.mpr hx
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add] at hh
    unfold X
    nlinarith
  · unfold X
    rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hd'.ne',Real.exp_log hp]
  · unfold D X
    rw [← Real.exp_mul,← Real.exp_nat_mul,one_div,← Real.exp_neg,← Real.exp_nat_mul,
      Real.exp_le_exp]
    push_cast
    field_simp
    linarith [mul_le_mul_of_nonneg_left hk hl]
  · unfold D
    rw [← Real.exp_mul,div_mul_eq_mul_div,div_le_iff₀ hp]
    apply hA.trans
    conv_rhs => rhs;rw [← Real.exp_log hp]
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith

end Window.Pairs
