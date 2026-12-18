module
public import ExactEKR

public section
namespace ExactEKR
open Finset

theorem small_witness :
    (4-1)*(13-10) > (10-2 : ℕ) ∧
    (B 13 10 4 2 1).card = 161 ∧ star 13 10 2 = 165 ∧
    (B 13 10 4 2 2).card = 166 ∧ Uniform 10 (B 13 10 4 2 2) ∧
    Wise 4 2 (B 13 10 4 2 2) := by
  refine ⟨by decide, ?_, by decide, ?_, uniform_B, wise_B (by decide)⟩
  · rw [count_B (by decide) (by decide) (by decide)]
    simp only [sum_range_succ, sum_range_zero]
    decide
  · rw [count_B (by decide) (by decide) (by decide)]
    simp only [sum_range_succ, sum_range_zero]
    decide

theorem product_six {n a : ℕ} (F : Family n) (h : a < F.card) :
    a ^ 6 < ∏ _j : Fin 6, F.card := by
  rw [prod_const, card_univ, Fintype.card_fin]
  exact Nat.pow_lt_pow_left h (by decide)

theorem common_witness :
    let p : ℝ := 853/1026
    let F := B 1026 853 6 4 2
    0 < p ∧ p < 5/6 ∧ 4 < threshold p 6 ∧
    (6-1)*(1026-853) > (853-4 : ℕ) ∧
    (B 1026 853 6 4 1).card < star 1026 853 4 ∧
    star 1026 853 4 < F.card ∧ Uniform 853 F ∧
    Cross 4 (fun _ : Fin 6 => F) ∧
    star 1026 853 4 ^ 6 < ∏ _j : Fin 6, F.card := by
  have ht : (4 : ℝ) < threshold (853/1026) 6 := by rw [real_test]; norm_num
  have hw : Wise 6 4 (B 1026 853 6 4 2) := wise_B (by decide)
  exact ⟨by norm_num, by norm_num, ht, by decide, large_first, large_second,
    uniform_B, hw, product_six _ large_second⟩

theorem frankl_wang_6_4 : ¬ FranklWang := by
  intro H
  obtain ⟨slack, first, center, second, level, wise⟩ := small_witness
  have h := H 13 10 4 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    slack (by rw [first, center]; decide) _ level wise
  rw [second, center] at h
  exact (by decide : ¬ (166 ≤ (165 : ℕ))) h

theorem tokushige_3 : ¬ Tokushige := by
  intro H
  obtain ⟨pos, bound, test, _, _, _, level, cross, violation⟩ := common_witness
  exact violation.not_ge (H 1026 853 6 4 (by decide) (by decide) (by decide) (by decide)
    (853/1026) (by norm_num) pos (by norm_num)
    (by norm_num; exact test.le) _ (fun _ => level) cross)

end ExactEKR
