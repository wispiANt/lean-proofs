module

public import EvenHulls.TriangleTemplate

@[expose] public section
noncomputable section
namespace EvenHulls.Triangle
open Real

lemma pi_lower : 3.141 ≤ π := by
  by_contra! h
  have hu := sin_le_sin_of_le_of_le_pi_div_two (x := π/6) (y := 0.5235)
    (by linarith [pi_pos]) (by linarith [two_le_pi]) (by linarith)
  rw [sin_pi_div_six] at hu
  have hl := sin_bound (show |(0.5235:ℝ)| ≤ 1 by norm_num)
  rw [abs_le,abs_of_pos (by norm_num : (0:ℝ) < 0.5235)] at hl
  linarith

lemma seventh_bounds :
    0.433 ≤ sin (π/7) ∧ 0.777 ≤ sin (2*(π/7)) ∧ 0.974 ≤ sin (3*(π/7)) := by
  have h := pi_lower
  have h₁ : 0.43328 ≤ sin 0.4485 := by
    have hl := sin_bound (show |(0.4485:ℝ)| ≤ 1 by norm_num)
    rw [abs_le,abs_of_pos (by norm_num : (0:ℝ) < 0.4485)] at hl
    linarith
  have h₂ : 0.89731 ≤ cos 0.4485 := by
    have hl := cos_bound (show |(0.4485:ℝ)| ≤ 1 by norm_num)
    rw [abs_le,abs_of_pos (by norm_num : (0:ℝ) < 0.4485)] at hl
    linarith
  constructor
  · apply le_trans _ (sin_le_sin_of_le_of_le_pi_div_two (x := 0.4485)
      (by linarith) (by linarith) (by linarith))
    linarith
  constructor
  · apply le_trans _ (sin_le_sin_of_le_of_le_pi_div_two (x := 2*0.4485)
      (by linarith) (by linarith) (by linarith))
    rw [sin_two_mul]
    linarith only [mul_le_mul h₁ h₂ (by norm_num) (by linarith)]
  rw [show 3*(π/7)=π/2-π/14 by ring, sin_pi_div_two_sub]
  apply le_trans _ (cos_le_cos_of_nonneg_of_le_pi (y := 0.225)
    (by linarith) (by linarith) (by linarith [pi_upper]))
  have hl := cos_bound (show |(0.225:ℝ)| ≤ 1 by norm_num)
  rw [abs_le,abs_of_pos (by norm_num : (0:ℝ) < 0.225)] at hl
  linarith

set_option maxHeartbeats 800000 in
lemma template_six : Template 0.98463 0.50781 6 := by
  refine ⟨7, ![0,1,1,1,1,1,1], by decide, ?_⟩
  norm_num [pairScore, projIdeal, ideal, Fin.sum_univ_succ]
  rw [show 4*(π/7) = π-3*(π/7) by ring, show 5*(π/7) = π-2*(π/7) by ring,
    show 6*(π/7) = π-π/7 by ring, sin_pi_sub, sin_pi_sub, sin_pi_sub]
  obtain ⟨h₁,h₂,h₃⟩ := seventh_bounds
  rw [abs_of_nonneg (by linarith : 0 ≤ sin (π/7)),
    abs_of_nonneg (by linarith : 0 ≤ sin (2*(π/7))),
    abs_of_nonneg (by linarith : 0 ≤ sin (3*(π/7)))]
  linarith
end EvenHulls.Triangle
