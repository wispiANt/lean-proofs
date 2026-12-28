module

public import Joined.PermutationVariance

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private theorem sum_fourth_le (b : ι → ℝ) {B : ℝ} (hb : ∀ i, |b i| ≤ B) :
    ∑ i, (b i ^ 2) ^ 2 ≤ B ^ 2 * ∑ i, b i ^ 2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have h : b i ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb i) _
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (b i))]

theorem permutation_score_abs_le (a b : ι → ℝ) {A B : ℝ}
    (hA : 0 ≤ A) (ha : ∀ i, |a i| ≤ A) (hb : ∀ i, |b i| ≤ B) (π : Equiv.Perm ι) :
    |permutationScore a b π| ≤ (Fintype.card ι : ℝ) * (A * B) := by
  unfold permutationScore
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  exact sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul (ha i) (hb (π i)) (abs_nonneg _) hA

private theorem square_fluctuation (f : Equiv.Perm ι → ℝ) (S M : ℝ)
    (hS : (𝔼 π, f π ^ 2) = S) (hM : ∀ π, |f π| ≤ M) :
    (𝔼 π, (f π ^ 2 - S) ^ 2) ≤ M ^ 2 * S := by
  have he : ∀ π, (f π ^ 2 - S) ^ 2 = f π ^ 4 - (2 * S) * f π ^ 2 + S ^ 2 := by
    intro π
    ring
  rw [expect_congr rfl (fun π _ => he π), expect_add_distrib, expect_sub_distrib,
    ← mul_expect, Fintype.expect_const, hS]
  have hf : (𝔼 π, f π ^ 4) ≤ M ^ 2 * S := by
    rw [← hS, mul_expect]
    apply expect_le_expect
    intro π _
    have hp : f π ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM π) _
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg (f π))]
  nlinarith [sq_nonneg S]

theorem permutation_variation_bound (a b : ι → ℝ) (ha : ∑ i, a i = 0)
    (hb : ∑ i, b i = 0) (hn : 1 < Fintype.card ι) {A B S : ℝ}
    (hA : 0 ≤ A) (hab : ∀ i, |a i| ≤ A) (hbb : ∀ i, |b i| ≤ B)
    (hS : (𝔼 π : Equiv.Perm ι, permutationScore a b π ^ 2) = S) :
    (𝔼 π : Equiv.Perm ι, (permutationVariation a b π - S) ^ 2) ≤
      4 * (A * B) ^ 2 * S := by
  let n : ℝ := Fintype.card ι
  have hn₁ : 1 < n := by dsimp [n]; exact_mod_cast hn
  have hn₀ : 0 < n := by linarith
  let c (i : ι) := a i ^ 2
  let d (i : ι) := b i ^ 2
  let c₀ (i : ι) := c i - 𝔼 j, c j
  let d₀ (i : ι) := d i - 𝔼 j, d j
  let T := (∑ i, c i) * ∑ j, d j
  have hT : T = (n - 1) * S := by
    have hs := permutation_score_second_moment a b ha hb hn
    rw [hS] at hs
    change S = T / (n - 1) at hs
    have := (eq_div_iff (show n - 1 ≠ 0 by linarith)).mp hs
    linarith
  have hscore (π : Equiv.Perm ι) :
      permutationScore c₀ d₀ π = permutationScore c d π - T / n := by
    rw [show permutationScore c₀ d₀ π = permutationScore c d π - (𝔼 j, c j) * ∑ j, d j
      from permutation_centered_score c d π]
    rw [Fintype.expect_eq_sum_div_card]
    change _ = _ - ((∑ j, c j) * ∑ j, d j) / n
    ring
  have hv (π : Equiv.Perm ι) : permutationVariation a b π - S =
      permutationScore c₀ d₀ π / 2 + (permutationScore a b π ^ 2 - S) / n := by
    rw [hscore]
    change permutationScore c d π / 2 + T / (2 * n) +
      permutationScore a b π ^ 2 / n - S = _
    rw [hT]
    field_simp
    <;> ring
  have hc : (∑ i, c₀ i ^ 2) ≤ A ^ 2 * ∑ i, c i :=
    (centered_coefficient_energy c).trans (sum_fourth_le a hab)
  have hd : (∑ i, d₀ i ^ 2) ≤ B ^ 2 * ∑ i, d i :=
    (centered_coefficient_energy d).trans (sum_fourth_le b hbb)
  have hcenter : (𝔼 π : Equiv.Perm ι, permutationScore c₀ d₀ π ^ 2) ≤ (A * B) ^ 2 * S := by
    rw [permutation_score_second_moment c₀ d₀ (centered_coefficient_sum c)
      (centered_coefficient_sum d) hn]
    change _ / (n - 1) ≤ _
    rw [div_le_iff₀ (by linarith : 0 < n - 1)]
    calc
      _ ≤ (A ^ 2 * ∑ i, c i) * (B ^ 2 * ∑ i, d i) :=
        mul_le_mul hc hd (sum_nonneg fun _ _ => sq_nonneg _) (by dsimp [c]; positivity)
      _ = (A * B) ^ 2 * T := by dsimp [T]; ring
      _ = _ := by rw [hT]; ring
  have hvar := square_fluctuation (permutationScore a b) S (n * (A * B)) hS
    (permutation_score_abs_le a b hA hab hbb)
  have hpt (π : Equiv.Perm ι) : (permutationVariation a b π - S) ^ 2 ≤
      (1 / 2) * permutationScore c₀ d₀ π ^ 2 +
        (2 / n ^ 2) * (permutationScore a b π ^ 2 - S) ^ 2 := by
    rw [hv]
    have h := sq_nonneg (permutationScore c₀ d₀ π / 2 -
      (permutationScore a b π ^ 2 - S) / n)
    field_simp at h ⊢
    nlinarith
  calc
    _ ≤ 𝔼 π : Equiv.Perm ι, ((1 / 2) * permutationScore c₀ d₀ π ^ 2 +
        (2 / n ^ 2) * (permutationScore a b π ^ 2 - S) ^ 2) :=
      expect_le_expect fun π _ => hpt π
    _ ≤ (1 / 2) * ((A * B) ^ 2 * S) + (2 / n ^ 2) * ((n * (A * B)) ^ 2 * S) := by
      rw [expect_add_distrib, ← mul_expect, ← mul_expect]
      gcongr
    _ ≤ _ := by
      have hs : 0 ≤ S := hS ▸ expect_nonneg (fun _ _ => sq_nonneg _)
      have he : 2 / n ^ 2 * ((n * (A * B)) ^ 2 * S) = 2 * ((A * B) ^ 2 * S) := by
        field_simp
      rw [he]
      nlinarith [mul_nonneg (sq_nonneg (A * B)) hs]

end WindowCompare
