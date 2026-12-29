module
public import Critical.Force
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Real Filter Topology
namespace Critical.TwoRow
variable {L x y b K α ε : ℝ}

theorem J_mono (a : x ∈ Set.Icc (0:ℝ) 1) (u : x ≤ y) (v : y ≤ 1) : J x ≤ J y := by
  have z := a.1
  have c := z.trans u
  rcases z.eq_or_lt with e|e
  · rw [← e,J,zero_mul]; unfold J; positivity
  have h := e.trans_le u
  have d := log_le_sub_one_of_pos (div_pos h e)
  rw [log_div h.ne' e.ne'] at d
  have w : x*(1-log x) ≤ y*(1-log y) := by
    have t := mul_le_mul_of_nonneg_right d z
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ e.ne'] at t
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr u) (log_nonpos c v)]
  unfold J
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (by linarith [log_nonpos z a.2]),
    sq_sqrt (by linarith [log_nonpos c v]),sq,sq,mul_assoc,mul_assoc y]
  exact mul_le_mul u w (mul_nonneg z (by linarith [log_nonpos z a.2])) c

theorem H_scale (a : x ∈ Set.Icc (0:ℝ) 1) (c : y ∈ Set.Icc (0:ℝ) 1)
    (u : x ≤ K*y) (v : 1 ≤ K) (L : ℝ) : H L x ≤ K*H L y := by
  have z : 0 ≤ K := by linarith
  have b : J x ≤ K*J y := by
    rcases le_or_gt x y with e|e
    · exact (J_mono a e c.2).trans (le_mul_of_one_le_left
        (mul_nonneg c.1 (sqrt_nonneg _)) v)
    have p : 0 < y := lt_of_not_ge fun f => e.le.not_gt (by
      have h := mul_nonpos_of_nonneg_of_nonpos z f
      linarith [a.1,c.1])
    rw [J,J,← mul_assoc]
    exact mul_le_mul u (sqrt_le_sqrt (sub_le_sub_left (log_le_log p e.le) _))
      (sqrt_nonneg _) (mul_nonneg z c.1)
  rw [H,H,mul_min_of_nonneg _ _ z]
  exact min_le_min b (by linarith only [mul_le_mul_of_nonneg_left u (sqrt_nonneg (1+L))])

theorem H_transfer (a : x ∈ Set.Icc (0:ℝ) 1) (c : y ∈ Set.Icc (0:ℝ) 1)
    (u : x ≤ y+b) (v : 0 ≤ b) (L : ℝ) : H L x ≤ 2*H L y+2*√(1+L)*b := by
  rcases le_total x (2*y) with f|f
  · exact (H_scale a c f (by norm_num) L).trans (le_add_of_nonneg_right (by positivity))
  exact (min_le_right _ _).trans (by
    linarith only [H_nonneg (L := L) c.1,
      mul_le_mul_of_nonneg_left (by linarith : x ≤ 2*b) (sqrt_nonneg (1+L))])

theorem H_ge (a : x ∈ Set.Icc (0:ℝ) 1) (l : 0 ≤ L) : x ≤ H L x := by
  have t : x ≤ J x := le_mul_of_one_le_right a.1 (one_le_sqrt.mpr (by linarith [log_nonpos a.1 a.2]))
  exact le_min t (le_mul_of_one_le_left a.1 (one_le_sqrt.mpr (by linarith)))

theorem clip_bound (s : Small α ε) (a : x ∈ Set.Icc (0:ℝ) 1) :
    J x ^ 2 ≤ H (scale ε) x ^ 2+ε*(1+scale ε)*x := by
  have l : 0 < scale ε := by linarith [s.low]
  have d := s.pos
  rcases le_total ε x with h|h
  · have m : J x ≤ √(1+scale ε)*x := by
      rw [J,mul_comm]
      exact mul_le_mul_of_nonneg_right (sqrt_le_sqrt
        (by unfold scale; linarith [log_le_log d h])) a.1
    rw [H,min_eq_left m]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) a.1)
  have g : x*(1-log x) ≤ ε*(1+scale ε) := by
    rcases a.1.eq_or_lt with e|e
    · rw [← e,zero_mul]; positivity
    have w := log_le_sub_one_of_pos (div_pos d e)
    rw [log_div d.ne' e.ne'] at w
    have u := mul_le_mul_of_nonneg_right w e.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ e.ne'] at u
    unfold scale
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h)
      (log_nonpos d.le (by linarith [s.half]))]
  rw [J,mul_pow,sq_sqrt (by linarith [log_nonpos a.1 a.2])]
  linarith only [mul_le_mul_of_nonneg_right g a.1,sq_nonneg (H (scale ε) x)]
end Critical.TwoRow
