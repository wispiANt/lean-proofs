module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Joined.PermutationExchange

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem permutation_step_expectation (f : Equiv.Perm ι → ℝ) :
    (∑ T : PermutationStep ι, permutationStepWeight ι * f T.1) =
      𝔼 π, f π := by
  rw [permutation_step_mean, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]

private def movePosition (i j : ι) : Equiv.Perm (Equiv.Perm ι) :=
  Function.Involutive.toPerm (fun π => (Equiv.swap i j).trans π)
    (fun π => by ext x; simp [Equiv.swap_apply_self])

theorem permutation_coordinate_mean (f : ι → ℝ) (i : ι) :
    (𝔼 π : Equiv.Perm ι, f (π i)) = 𝔼 j, f j := by
  have h (j : ι) :
      (𝔼 π : Equiv.Perm ι, f (π j)) = 𝔼 π : Equiv.Perm ι, f (π i) :=
    Fintype.expect_equiv (movePosition i j) _ _ (fun π => by
      change f (π j) = f (π (Equiv.swap i j i))
      rw [Equiv.swap_apply_left])
  calc
    _ = 𝔼 j : ι, 𝔼 π : Equiv.Perm ι, f (π j) := by
      rw [expect_congr rfl (fun j _ => h j), Fintype.expect_const]
    _ = 𝔼 π : Equiv.Perm ι, 𝔼 j : ι, f (π j) := expect_comm _ _ _
    _ = _ := by
      rw [expect_congr rfl (fun π _ => Fintype.expect_equiv π _ _ (fun _ => rfl)),
        Fintype.expect_const]

theorem permutation_score_mean (a b : ι → ℝ) :
    (𝔼 π : Equiv.Perm ι, permutationScore a b π) =
      (∑ i, a i) * (𝔼 j, b j) := by
  simp only [permutationScore, expect_sum_comm, ← mul_expect, permutation_coordinate_mean,
    sum_mul]

theorem permutation_score_second_moment (a b : ι → ℝ)
    (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0) (hn : 1 < Fintype.card ι) :
    (𝔼 π : Equiv.Perm ι, permutationScore a b π ^ 2) =
      (∑ i, a i ^ 2) * (∑ j, b j ^ 2) / ((Fintype.card ι : ℝ) - 1) := by
  have hn₁ : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have hm := (permutation_exchange_pair a b ha hb 1 zero_lt_one).mean_V
  simp only [one_pow, div_one] at hm
  rw [permutation_step_expectation, permutation_step_expectation (fun π => permutationScore a b π ^ 2)] at hm
  have he (c : ℝ) (f : Equiv.Perm ι → ℝ) :
      (𝔼 π, f π / c) = (𝔼 π, f π) / c := by
    simp only [div_eq_mul_inv, ← expect_mul]
  have hs : (𝔼 π : Equiv.Perm ι, ∑ i, a i ^ 2 * b (π i) ^ 2) =
      (∑ i, a i ^ 2) * (∑ j, b j ^ 2) / Fintype.card ι := by
    have he (i : ι) := permutation_coordinate_mean (fun j => b j ^ 2) i
    simp only [expect_sum_comm, ← mul_expect, he]
    rw [← sum_mul, Fintype.expect_eq_sum_div_card, mul_div_assoc]
  simp only [permutationVariation, expect_add_distrib, he, Fintype.expect_const, hs] at hm
  field_simp [show (Fintype.card ι : ℝ) - 1 ≠ 0 by linarith]
  have hn₀ : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  field_simp [hn₀] at hm
  nlinarith

theorem centered_coefficient_sum (a : ι → ℝ) :
    (∑ i, (a i - (𝔼 j, a j))) = 0 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, Fintype.expect_eq_sum_div_card]
  field_simp
  <;> ring

theorem centered_coefficient_energy (a : ι → ℝ) :
    (∑ i, (a i - (𝔼 j, a j)) ^ 2) ≤ ∑ i, a i ^ 2 := by
  let m : ℝ := 𝔼 i, a i
  have h : (∑ i, (a i - m)) = 0 := centered_coefficient_sum a
  have hs : (∑ i, a i) = (Fintype.card ι : ℝ) * m := by
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ] at h
    linarith
  change (∑ i, (a i - m) ^ 2) ≤ _
  simp only [show ∀ i, (a i - m) ^ 2 = a i ^ 2 - (2 * m) * a i + m ^ 2 by
      intro i; ring, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
    nsmul_eq_mul, card_univ, hs]
  nlinarith [mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) (sq_nonneg m)]

theorem permutation_centered_score (a b : ι → ℝ) (π : Equiv.Perm ι) :
    permutationScore (fun i => a i - 𝔼 j, a j) (fun i => b i - 𝔼 j, b j) π =
      permutationScore a b π - (𝔼 j, a j) * (∑ j, b j) := by
  have ha := centered_coefficient_sum a
  calc
    _ = permutationScore (fun i => a i - 𝔼 j, a j) b π := by
      unfold permutationScore
      simp only [mul_sub, sum_sub_distrib]
      rw [← sum_mul, ha, zero_mul, sub_zero]
    _ = _ := by
      simp only [permutationScore, sub_mul, sum_sub_distrib, ← mul_sum, Equiv.sum_comp π b]

end WindowCompare
