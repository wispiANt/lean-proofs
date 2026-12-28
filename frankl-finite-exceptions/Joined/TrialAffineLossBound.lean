module

public import Joined.TrialTwoAffine

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_affine_loss_bound {α : Type*} (S : Finset α) (k : ℕ)
    (hk : k ≤ S.card) (hs : 2 ≤ S.card) (c : α → ℝ)
    (L : ℝ) (hL : 0 ≤ L) (hc : ∀ x ∈ S, |c x| ≤ L) (a : ℝ) :
    0 ≤ trialAffineLoss S k c a ∧ trialAffineLoss S k c a ≤
      (4*|a| *L + 1/S.card)*trialAffineVar S k c a := by
  let n := (S.card : ℝ)
  let m := ((min k (S.card-k) : ℕ) : ℝ)
  let b (x : α) := a*(c x-labelAverage S c)
  let Q := ∑ x ∈ S, b x ^ 2
  let r := (k : ℝ)*(n-k)/(n*(n-1))
  have hn : 2 ≤ n := by unfold n; exact_mod_cast hs
  have hn₀ : 0 < n := by linarith
  have hn₁ : 0 < n-1 := by linarith
  have hk' : (k : ℝ) ≤ n := by unfold n; exact_mod_cast hk
  have hm : 0 ≤ m := by unfold m; positivity
  have hr : 0 ≤ r := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hk'))
    (by positivity)
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hbar : |labelAverage S c| ≤ L := by
    have hne : S.Nonempty := card_pos.mp (by omega)
    unfold labelAverage
    rw [← expect_eq_sum_div_card]
    exact (abs_expect_le _ _).trans (expect_le hne hc)
  have hb : (∑ x ∈ S, |b x|^3) ≤ (2*|a| *L)*Q := by
    unfold Q
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    have he : |b x| ≤ 2*|a| *L := by
      unfold b
      rw [abs_mul,show 2*|a| *L = |a| *(L+L) by ring]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hc x hx) hbar))
        (abs_nonneg _)
    rw [pow_succ',sq_abs]
    exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
  have hratio : m/n ≤ 2*r := by
    have hx : m ≤ k := by unfold m; exact_mod_cast min_le_left k (S.card-k)
    have hy : m ≤ n-k := by
      unfold n m
      rw [← Nat.cast_sub hk]
      exact_mod_cast min_le_right k (S.card-k)
    unfold r
    rw [← mul_div_assoc,div_le_div_iff₀ hn₀ (by positivity)]
    have h : m*(n-1) ≤ 2*(k:ℝ)*(n-k) := by
      nlinarith [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hk'),
        mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg (α := ℝ) k)]
    nlinarith only [mul_le_mul_of_nonneg_left h hn₀.le]
  change 0 ≤ m/n*(∑ x ∈ S, |b x|^3)+r*Q/n ∧
    m/n*(∑ x ∈ S, |b x|^3)+r*Q/n ≤ (4*|a| *L+1/n)*(r*Q)
  refine ⟨by positivity,?_⟩
  refine le_trans (add_le_add_left (mul_le_mul hratio hb (by positivity) (by positivity)) _) ?_
  exact le_of_eq (by ring)

end Window.Pairs
