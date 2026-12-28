module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

theorem finite_cubic_expectation_contraction {Ω : Type*} (V : Finset Ω) (f : Ω → ℝ) :
    |𝔼 x ∈ V, f x|^3 ≤ 𝔼 x ∈ V, |f x|^3 := by
  by_cases hV : V.Nonempty
  · have hV' : 0 < (V.card : ℝ) := by exact_mod_cast card_pos.mpr hV
    have H : (∑ x ∈ V, |f x|)^3 ≤ (V.card : ℝ)^2*∑ x ∈ V, |f x|^3 := by
      have H := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg V
        (f := fun x => |f x|) (p := 3) (by norm_num) (fun x _ => abs_nonneg (f x))
      norm_num at H
      exact H
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_expect_le _ _) 3).trans ?_
    simp only [expect_eq_sum_div_card,div_pow]
    refine (div_le_div_of_nonneg_right H (by positivity)).trans_eq ?_
    field_simp
  · simp [not_nonempty_iff_eq_empty.mp hV]

/-- Minkowski's inequality in the normalized finite cubic norm. -/
theorem finite_cubic_norm_sum {Ω J : Type*} (V : Finset Ω) (J₀ : Finset J)
    (f : J → Ω → ℝ) :
    (𝔼 x ∈ V, |∑ j ∈ J₀, f j x|^3)^(1/3 : ℝ) ≤
      ∑ j ∈ J₀, (𝔼 x ∈ V, |f j x|^3)^(1/3 : ℝ) := by
  classical
  let norm (F : Ω → ℝ) := (𝔼 x ∈ V, |F x|^3)^(1/3 : ℝ)
  have hTriangle (F G : Ω → ℝ) : norm (fun x => F x+G x) ≤ norm F+norm G := by
    have H := Real.Lp_add_le V F G (p := 3) (by norm_num)
    have hN (G : Ω → ℝ) : norm G =
        (∑ x ∈ V, |G x|^3)^(1/3 : ℝ)/((V.card : ℝ)^(1/3 : ℝ)) := by
      unfold norm
      rw [expect_eq_sum_div_card,Real.div_rpow
        (sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)]
    simp only [hN,← add_div]
    norm_num at H
    exact div_le_div_of_nonneg_right H (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  change norm (fun x => ∑ j ∈ J₀, f j x) ≤ ∑ j ∈ J₀, norm (f j)
  induction J₀ using Finset.induction_on with
  | empty => norm_num [norm,Real.zero_rpow]
  | insert j J hJ ih =>
    simp only [sum_insert hJ]
    exact (hTriangle (f j) _).trans (add_le_add (le_refl _) ih)

end WindowRanks
