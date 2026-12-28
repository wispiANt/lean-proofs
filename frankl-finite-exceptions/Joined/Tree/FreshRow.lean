module

public import Joined.Spectral

@[expose] public section

universe u v w

open Finset Last.Lev
open scoped BigOperators InnerProductSpace

namespace WindowTree

variable {α : Type u} [decAlpha : DecidableEq α]

private theorem zero_const_projection (I : Finset α) (k : ℕ) (f : Finset α → ℝ)
    (hf : (∑ X ∈ I.powersetCard k, f X) = 0) :
    pr I k 0 (res I k f) = 0 := by
  rw [pr_apply, V_zero]
  simp only [zero_add, Submodule.starProjection_bot, zero_apply, sub_zero]
  apply (Submodule.starProjection_apply_eq_zero_iff _).mpr
  rw [Submodule.mem_orthogonal]
  intro g hg
  unfold V at hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨J,⟨_,hJ⟩,rfl⟩ := hg
    have h : J = ∅ := card_eq_zero.mp (by omega)
    subst J
    simpa only [inner_res, sub, empty_subset, ite_true, one_mul] using hf
  | zero => simp
  | add g g' _ _ h h' => rw [inner_add_left, h, h', add_zero]
  | smul c g _ h => rw [inner_smul_left, h, mul_zero]

/-- Averaging a centered test over a fresh row avoiding a uniform
set of used labels. This one-part bound is applied conditionally on
the present row, whose complement is the population I. -/
theorem fresh_avoidance_centered_square (I : Finset α) (a k : ℕ)
    (ha : a < I.card) (hk : k < I.card) (hfit : a+k ≤ I.card)
    (f : Finset α → ℝ) (hf : (∑ X ∈ I.powersetCard k, f X) = 0) :
    ms I a (Last.disMean I k f) ≤
      (((a : ℝ)/(I.card-k : ℕ)) * ((k : ℝ)/(I.card-a : ℕ))) * ms I k f := by
  let r := ((a : ℝ)/(I.card-k : ℕ)) * ((k : ℝ)/(I.card-a : ℕ))
  have h₁ : ((a : ℝ)/(I.card-k : ℕ)) ≤ 1 := div_le_one_of_le₀
    (by exact_mod_cast (show a ≤ I.card-k by omega)) (by positivity)
  have h₂ : ((k : ℝ)/(I.card-a : ℕ)) ≤ 1 := div_le_one_of_le₀
    (by exact_mod_cast (show k ≤ I.card-a by omega)) (by positivity)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by
    dsimp [r]
    exact (mul_le_mul h₁ h₂ (by positivity) zero_le_one).trans_eq (one_mul _)
  have hsq (j : ℕ) (hj : 1 ≤ j) : tsq (A := k) (B := a) I.card j ≤ r := by
    calc
      _ ≤ r^j := by
        unfold tsq r
        rw [mul_pow]
        exact mul_le_mul (cf_le (by omega : k+a ≤ I.card) hk) (cf_le hfit ha)
          (cf_nonneg _ _ _ _) (by positivity)
      _ ≤ r := by simpa only [pow_one] using pow_le_pow_of_le_one hr hr1 hj
  rw [Last.disMean_eq, ms_dis hfit, ms_split]
  change _ ≤ r * _
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j = 0
  · subst j
    simp [zero_const_projection I k f hf]
  · exact mul_le_mul_of_nonneg_right (hsq j (by omega)) (sq_nonneg _)

/-- Subtract the unrestricted fresh-row mean before applying the
avoidance estimate for an arbitrary bounded test. -/
theorem fresh_avoidance_square (I : Finset α) (a k : ℕ)
    (ha : a < I.card) (hk : k < I.card) (hfit : a+k ≤ I.card)
    (f : Finset α → ℝ) (hbound : ∀ X ∈ I.powersetCard k, |f X| ≤ 1) :
    let m := 𝔼 X ∈ I.powersetCard k, f X
    ms I a (fun U => Last.disMean I k f U - m) ≤
      (((a : ℝ)/(I.card-k : ℕ)) * ((k : ℝ)/(I.card-a : ℕ))) := by
  intro m
  let g X := f X-m
  have hg : (∑ X ∈ I.powersetCard k, g X) = 0 := by
    simp only [g, sum_sub_distrib, sum_const, nsmul_eq_mul]
    dsimp [m]
    rw [expect_eq_sum_div_card, mul_comm, div_mul_cancel₀, sub_self]
    exact_mod_cast (powersetCard_nonempty.mpr hk.le).card_ne_zero
  have hdis : ms I a (fun U => Last.disMean I k f U - m) = ms I a (Last.disMean I k g) := by
    rw [ms_apply, ms_apply]
    apply expect_congr rfl
    intro U hU
    congr 1
    rw [Last.disMean_eq, Last.disMean_eq, dis_apply, dis_apply]
    change _ = (𝔼 X ∈ (I \ U).powersetCard k, (f X - m))
    have hcard : k ≤ (I \ U).card := by rw [card_out hU]; omega
    rw [expect_sub_distrib, expect_const (powersetCard_nonempty.mpr hcard)]
  rw [hdis]
  have hg₂ : ms I k g ≤ 1 := by
    rw [ms_apply]
    have hm : (𝔼 X ∈ I.powersetCard k, f X) = m := rfl
    have hm₂ : (𝔼 _X ∈ I.powersetCard k, m^2) = m^2 :=
      expect_const (powersetCard_nonempty.mpr hk.le) _
    have hbound₂ : (𝔼 X ∈ I.powersetCard k, (f X)^2) ≤ 1 :=
      (expect_le_expect (g := fun _ => 1) (fun X hX => by
        simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hbound X hX) 2)).trans_eq
        (expect_const (powersetCard_nonempty.mpr hk.le) _)
    have he (X : Finset α) : g X^2 = f X^2 - (2*m)*f X + m^2 := by dsimp [g]; ring
    simp only [he, expect_add_distrib, expect_sub_distrib, ← mul_expect, hm, hm₂]
    nlinarith only [hbound₂,sq_nonneg m]
  exact (fresh_avoidance_centered_square I a k ha hk hfit g hg).trans
    (mul_le_of_le_one_right (by positivity) hg₂)

end WindowTree
