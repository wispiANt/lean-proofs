module
public import Multipartite.Parameters
@[expose] public section
namespace Gap.Construction
open Real

theorem slack {e : ℝ} {L T : ℕ} (he : 0 < e) (he' : e ≤ 1/100)
    (hl : (10:ℝ)+L ≤ e^2*T/8) (ht : 256 ≤ e^6*T) :
    let t := ⌊(1-3*e)*T⌋₊
    let τ := (1-e)*T
    let h := e*T/2
    t+L < T ∧ (T:ℝ)/2 ≤ t ∧ (T:ℝ)/(1+8*e) ≤ (1-e)*t ∧ h+τ+L ≤ T ∧
      (∀ j : ℕ, h < j → t * (((j : ℝ)+L)/τ) ≤ (1-e)*j) ∧
      ((T:ℝ)+1)*exp (-(e^2*h)/2) ≤ exp (-(e^3*T)/8) := by
  intro t τ h
  have hT : 0 < T := Nat.pos_of_ne_zero (by intro hz; norm_num [hz] at ht)
  have hT' : 0 < (T:ℝ) := by positivity
  have heT : e^2*T ≤ e*T := by
    exact mul_le_mul_of_nonneg_right (by nlinarith) hT'.le
  have hL : 0 ≤ (L:ℝ) := by positivity
  have upper : (t:ℝ) ≤ (1-3*e)*T :=
    Nat.floor_le (mul_nonneg (by linarith) hT'.le)
  have lower : (1-4*e)*T ≤ (t:ℝ) := by
    have : (1-3*e)*T < (t:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have : (t:ℝ) + L < T := by linarith
    exact_mod_cast this
  · apply le_trans _ lower
    linarith [mul_le_mul_of_nonneg_right he' hT'.le]
  · rw [div_le_iff₀ (by positivity)]
    have hp : 1 ≤ (1-e)*(1-4*e)*(1+8*e) := by
      nlinarith [mul_le_mul_of_nonneg_right he' he.le, pow_pos he 3]
    have hq := mul_le_mul_of_nonneg_left lower
      (show 0 ≤ (1-e)*(1+8*e) from mul_nonneg (by linarith) (by positivity))
    linarith [mul_le_mul_of_nonneg_right hp hT'.le]
  · unfold h τ
    linarith
  · intro j hj
    have hτ : 0 < τ := mul_pos (by linarith) hT'
    rw [← mul_div_assoc, div_le_iff₀ hτ]
    apply le_trans (mul_le_mul_of_nonneg_right upper (by positivity))
    have haux : (1-3*e)*(j+L) ≤ (1-e)*j*(1-e) := by
      unfold h at hj
      linarith [mul_le_mul_of_nonneg_left hj.le he.le, mul_nonneg he.le hL,
        mul_nonneg (sq_nonneg e) (Nat.cast_nonneg (α := ℝ) j)]
    unfold τ
    linarith [mul_le_mul_of_nonneg_right haux hT'.le]
  · rw [← le_div_iff₀ (exp_pos _), ← exp_sub]
    unfold h
    rw [show -(e^3*T)/8 - -(e^2*(e*T/2))/2 = e^3*T/8 by ring]
    apply le_trans _ (pow_div_factorial_le_exp _ (by positivity) 2)
    norm_num [Nat.factorial]
    linarith [mul_le_mul_of_nonneg_right ht hT'.le, show (1:ℝ) ≤ T by exact_mod_cast hT]
end Gap.Construction
