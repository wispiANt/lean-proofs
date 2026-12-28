module

public import Joined.Tree.CurvatureSliceMoments

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace WindowTree

variable {α : Type*} [DecidableEq α]

/-- Choosing a uniform label from a uniform nonempty slice gives the
uniform law on the population, for both a row and its complement. -/
theorem slice_label_marginals (A : Finset α) (k : ℕ) (hk : 0 < k) (hkA : k < A.card)
    (c : α → ℝ) :
    smean A k (fun X => 𝔼 x ∈ X, c x) = 𝔼 x ∈ A, c x ∧
      smean A k (fun X => 𝔼 x ∈ A \ X, c x) = 𝔼 x ∈ A, c x := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hd' : ((A.card-k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.sub_pos_iff_lt.mpr hkA).ne'
  have hkM : (k : ℝ) ≤ A.card := by exact_mod_cast hkA.le
  constructor
  · simp only [expect_eq_sum_div_card]
    rw [smean_congr (g := fun X => (k : ℝ)⁻¹ * ∑ x ∈ X, c x)
      (fun X _ hX => by rw [hX,div_eq_inv_mul]),smean_mul_left,smean_linear hkA.le]
    field_simp
  · simp only [expect_eq_sum_div_card]
    have he (X : Finset α) (hX : X ⊆ A) (hc : X.card = k) :
        (∑ x ∈ A \ X, c x) / # (A \ X) =
          ((A.card-k : ℕ) : ℝ)⁻¹ * ((∑ x ∈ A, c x)-(∑ x ∈ X, c x)) := by
      rw [card_sdiff_of_subset hX,hc,div_eq_inv_mul]
      congr 1
      linarith only [sum_sdiff hX (f := c)]
    rw [smean_congr he,smean_mul_left,smean_sub,smean_const hkA.le,smean_linear hkA.le,
      Nat.cast_sub hkA.le]
    have ha := (Nat.cast_pos.mpr (hk.trans hkA) : (0 : ℝ) < A.card)
    have hnk : (A.card : ℝ)-k ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hkA))
    field_simp

/-- Exact squared conditional means of a uniform label selected from
the row or from its complement, for a centered score population. -/
theorem slice_label_drift_square (A : Finset α) (k : ℕ) (hkA : k < A.card)
    (c : α → ℝ) (hc : ∑ x ∈ A, c x = 0) :
    let V := ((k : ℝ)*(A.card-k)/(A.card*(A.card-1))) * (∑ x ∈ A, (c x)^2)
    smean A k (fun X => (𝔼 x ∈ X, c x)^2) = V/(k : ℝ)^2 ∧
      smean A k (fun X => (𝔼 x ∈ A \ X, c x)^2) = V/((A.card : ℝ)-k)^2 := by
  intro V
  have hV : smean A k (fun X => (∑ x ∈ X, c x)^2) = V := by
    have h := (conditional_slice_score_moments A k hkA.le c).2
    simpa only [V,hc,zero_div,mul_zero,sub_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] using h
  constructor
  · rw [smean_congr (g := fun X => ((k : ℝ)^2)⁻¹ * (∑ x ∈ X, c x)^2)
      (fun X _ hX => by rw [expect_eq_sum_div_card,hX,div_pow,div_eq_inv_mul]),
      smean_mul_left,hV,div_eq_inv_mul]
  · have he (X : Finset α) (hX : X ⊆ A) (hcard : X.card = k) :
        (𝔼 x ∈ A \ X, c x)^2 = (((A.card : ℝ)-k)^2)⁻¹*(∑ x ∈ X, c x)^2 := by
      have hs : (∑ x ∈ A \ X, c x) = -(∑ x ∈ X, c x) := by
        linarith only [sum_sdiff hX (f := c),hc]
      rw [expect_eq_sum_div_card,hs,card_sdiff_of_subset hX,hcard,
        Nat.cast_sub hkA.le,div_pow,neg_sq,div_eq_inv_mul]
    rw [smean_congr he,smean_mul_left,hV,div_eq_inv_mul]

omit [DecidableEq α] in
/-- The conditional mean increment of an exchange is precisely the
difference between the two available-label means. Its second moment
is bounded by the corresponding mean label squares. -/
theorem curvature_label_increment {β : Type*} [DecidableEq β]
    (S : Finset α) (T : Finset β) (hS : S.Nonempty) (hT : T.Nonempty)
    (c : α → ℝ) (d : β → ℝ) (P : ℝ) :
    (𝔼 x ∈ S, 𝔼 y ∈ T, (c x-d y)/P) =
        ((𝔼 x ∈ S, c x)-(𝔼 y ∈ T, d y))/P ∧
      (𝔼 x ∈ S, 𝔼 y ∈ T, ((c x-d y)/P)^2) ≤
        2*((𝔼 x ∈ S, (c x)^2)+(𝔼 y ∈ T, (d y)^2))/P^2 := by
  constructor
  · simp only [← expect_div,expect_sub_distrib,expect_const hS,expect_const hT]
  · calc
      _ ≤ 𝔼 x ∈ S, 𝔼 y ∈ T, (2*((c x)^2+(d y)^2))/P^2 := by
        refine expect_le_expect (fun x _ => expect_le_expect fun y _ => ?_)
        rw [div_pow]
        exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (c x + d y)]) (by positivity)
      _ = _ := by
        simp only [← expect_div,← mul_expect,expect_add_distrib,expect_const hS,expect_const hT]

end WindowTree
