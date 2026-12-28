module

public import Joined.PairCutoffLaws
public import Joined.RoundingPolynomialTailSum

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Average a private statistic by conditioning on the private
choice first. -/
theorem private_rank_average_by_choice {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (F : ChainOrders b → Fin f.count → ℝ) :
    f.average F = ∑ u, f.weight u*(𝔼 o, F o u) := by
  unfold PrivateRankTests.average Window.expectation
  rw [← expect_eq_sum_div_card,expect_sum_comm]
  simp only [← mul_expect]

theorem private_rank_average_div_const {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (F : ChainOrders b → Fin f.count → ℝ) (t : ℝ) :
    f.average (fun o u => F o u/t) = f.average F/t := by
  unfold PrivateRankTests.average Window.expectation
  simp only [← mul_div_assoc,← sum_div,div_div,mul_comm (a := t)]

theorem private_rank_average_choice_bound {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (F : ChainOrders b → Fin f.count → ℝ) (B : ℝ)
    (hB : ∀ u, (𝔼 o, F o u) ≤ B) :
    f.average F ≤ B := by
  rw [private_rank_average_by_choice]
  exact (sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hB u) (hf.1 u))).trans_eq
    (by rw [← sum_mul,hf.2.1,one_mul])

theorem private_rank_average_cubic_from_twelfth {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (S : ℝ) (hS : 0 < S) :
    f.average (fun o u => (|(f.cutoff o u : ℝ)|/S)^3) ≤
      1+f.average (fun o u => |(f.cutoff o u : ℝ)|^12)/S^12 := by
  have h (x : ℝ) : (|x|/S)^3 ≤ 1+(|x|/S)^12 := by
    let v := |x|/S
    have hv : 0 ≤ v := div_nonneg (abs_nonneg _) hS.le
    by_cases h₁ : v ≤ 1
    · exact (show v^3 ≤ 1 from pow_le_one₀ hv h₁).trans (le_add_of_nonneg_right (pow_nonneg hv _))
    · have h₁' : 1 ≤ v := le_of_not_ge h₁
      have h₉ : 1 ≤ v^9 := one_le_pow₀ h₁'
      have H := mul_le_mul_of_nonneg_left h₉ (pow_nonneg hv 3)
      exact (show v^3 ≤ v^12 by simpa only [mul_one,← pow_add] using H).trans
        (le_add_of_nonneg_left zero_le_one)
  unfold PrivateRankTests.average Window.expectation
  refine (div_le_div_of_nonneg_right (sum_le_sum fun o _ => sum_le_sum fun u _ =>
    mul_le_mul_of_nonneg_left (h (f.cutoff o u : ℝ)) (hf.1 u)) (Nat.cast_nonneg _)).trans_eq ?_
  simp only [mul_add,mul_one,sum_add_distrib,hf.2.1,sum_const,card_univ,nsmul_eq_mul,mul_one,
    add_div,div_pow,← mul_div_assoc,← sum_div,div_div]
  have hDen : (Fintype.card (ChainOrders b) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := ChainOrders b)
  rw [div_self hDen]
  rw [mul_comm (a := (S^12))]

end WindowRanks
