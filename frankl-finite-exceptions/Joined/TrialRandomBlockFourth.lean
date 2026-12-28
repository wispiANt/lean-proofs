module

public import Joined.TrialExchangeScore
public import Joined.TrialUniformOrder

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_random_block_fourth {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (c : α → ℝ) (hc : ∑ x, c x = 0)
    (L P η : ℝ) (hL : 0 ≤ L) (hP : 0 < P) (hη : 0 < η)
    (habs : ∀ x, |c x| ≤ L) (hk : (η*P)^2 ≤ A.card) :
    (𝔼 π : Equiv.Perm α, (𝔼 x ∈ A.map π.toEmbedding, c x)^4) ≤
      (40322 * Real.exp 4 * ((L^2)^2 + L^2 * L^2)) * (1/(η*P))^4 := by
  let k := (A.card : ℝ)
  have hk₀ : 0 < k := lt_of_lt_of_le (by positivity : 0 < (η*P)^2) hk
  have hk₁ : 1 ≤ k := by
    have h : 0 < A.card := by unfold k at hk₀; exact_mod_cast hk₀
    unfold k; exact_mod_cast (show 1 ≤ A.card from h)
  have hn : k ≤ ((univ : Finset α).card : ℝ) := by
    unfold k; exact_mod_cast card_le_card (subset_univ A)
  have hv : k / (univ : Finset α).card * (∑ x, c x ^ 2) ≤ L^2 * Real.sqrt k ^ 2 := by
    have hn' := hk₀.trans_le hn
    calc
      _ ≤ k / (univ : Finset α).card * (∑ _x : α, L^2) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (habs x) _
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,Real.sq_sqrt hk₀.le]
        field_simp
  have hb := trial_block_mean_fourth univ A.card (card_le_card (subset_univ A)) c hc
    k (Real.sqrt k) L (L^2) 1 hk₀ (Real.one_le_sqrt.mpr hk₁) hL (sq_nonneg _) one_pos
    (fun x _ => habs x) (by rw [one_mul]) hv
  refine (trial_permutation_slice A (fun R => (𝔼 x ∈ R, c x)^4)).le.trans (hb.trans ?_)
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
  rw [one_mul,div_le_div_iff₀ hk₀ (by positivity),one_mul]
  have he : η*P ≤ Real.sqrt k := Real.le_sqrt_of_sq_le hk
  exact (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg k)).trans_eq (Real.mul_self_sqrt hk₀.le)

end Window.Pairs
