module

public import Joined.Recover.SectionPriceSelection

@[expose] public section

open Finset

namespace Window.Recover

theorem section_terminal_weight_bound (s : Sequence) (σ : SectionSpec s) (i : ℕ)
    (hB : 0 < σ.B i) (hr : 0 < (s.params i).r)
    {pl pr : Fin ((σ.B i)^2+1) → ℝ} (hL : ∀ j, 0 ≤ pl j) (hR : ∀ j, 0 ≤ pr j)
    (v : Diffuse.Vec (σ.middle i)) :
    pl (Fin.last ((σ.B i)^2))+pr (Fin.last ((σ.B i)^2)) ≤
      Real.sqrt (2/(σ.B i : ℝ))*Real.sqrt (σ.testVariance i (sectionCellMarks pl pr) v) := by
  let B := σ.B i
  let r := (s.params i).r
  let m (p : Fin (B^2+1) → ℝ) (c : Fin (B^2)) := endMark Fin.val p c.val
  let rate (c : ℕ) := (endCut r B (c+1)-endCut r B c : ℕ)/(r : ℝ)
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hSum : (∑ c : Fin (B^2), rate c.val) = B := by
    rw [Fin.sum_univ_eq_sum_range]
    dsimp [rate]
    rw [← sum_div,← Nat.cast_sum,endCut_increment_sum,endCut_last hB,Nat.cast_mul,
      mul_div_cancel_right₀ _ hr'.ne']
  have hTerminal (p : Fin (B^2+1) → ℝ) (hp : ∀ j, 0 ≤ p j) :
      (B : ℝ)*(p (Fin.last (B^2)))^2 ≤ ∑ c : Fin (B^2), rate c.val*(m p c)^2 := by
    rw [← hSum,sum_mul]
    apply sum_le_sum
    intro c _
    have hh := endMark_terminal Fin.val p hp (Fin.last (B^2)) c.isLt
    have h₁ := (hp (Fin.last (B^2))).trans hh
    have h₂ := mul_le_mul hh hh (hp _) h₁
    exact mul_le_mul_of_nonneg_left (by simpa only [pow_two] using h₂) (by dsimp [rate]; positivity)
  let V := σ.testVariance i (sectionCellMarks pl pr) v
  have hV : (B : ℝ)*((pl (Fin.last (B^2)))^2+(pr (Fin.last (B^2)))^2) ≤ V := by
    unfold V SectionSpec.testVariance
    change (B : ℝ)*((pl (Fin.last (B^2)))^2+(pr (Fin.last (B^2)))^2) ≤
      (∑ c : EndCell B, rate c.2.val*(sectionCellMarks pl pr c)^2)+‖v‖^2
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,sectionCellMarks,ite_true,Bool.false_eq_true,if_false,neg_sq]
    have h₁ := hTerminal pl hL
    have h₂ := hTerminal pr hR
    dsimp [m] at h₁ h₂
    linarith only [h₁,h₂,sq_nonneg ‖v‖]
  have hV₀ : 0 ≤ V := (mul_nonneg hB'.le (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans hV
  exact bounded_width_terminal_price hB' (Real.sqrt_nonneg V)
    (hV.trans_eq (Real.sq_sqrt hV₀).symm)

end Window.Recover
