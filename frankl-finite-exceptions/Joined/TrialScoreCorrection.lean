module

public import Joined.TrialSharedInside
public import Joined.TrialSplitDrift

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace Window.Pairs

/-- The shared-label part of the first-order term charges the score
bound divided by P and the marked L² comparison. The first test is a
function of the full row and may be signed. -/
theorem trial_shared_label_score_correction {α : Type*} [DecidableEq α]
    (M : Finset α) (a k : ℕ) (hk : 0 < k) (hroom : a + 2 * k ≤ M.card)
    (f g : Finset α → ℝ) (c : α → ℝ) (P L R E : ℝ) (hP : 0 < P)
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hc : ∀ x ∈ M, |c x| ≤ L)
    (hf : smean M (a+1) (fun X => f X ^ 2) ≤ R ^ 2)
    (hg : smean M k (fun Y => g Y ^ 2) ≤ E ^ 2) :
    |smean M (a+1) (fun X => 𝔼 x ∈ X, (f X * (c x / P)) *
      (smean (M \ X) (k - 1) (fun Y => g (insert x Y)) -
        smean (M \ X) k g))| ≤ (R * (L / P)) * (2 * E / Real.sqrt k) := by
  apply trial_shared_inside_weighted M a k hk hroom
    (fun X x => f X * (c x / P)) g _ E (by positivity) hE _ hg
  rw [mul_pow, mul_comm (R ^ 2)]
  have h := mul_le_mul_of_nonneg_left hf (sq_nonneg (L / P))
  rw [← smean_mul_left] at h
  refine le_trans ?_ h
  apply expect_le_expect
  intro X hX
  have hne : X.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp hX).2]; omega)
  refine expect_le hne fun x hx => ?_
  rw [mul_pow, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg (f X))
  have hscore : |c x / P| ≤ L / P := by
    rw [abs_div, abs_of_pos hP]
    exact div_le_div_of_nonneg_right (hc x ((mem_powersetCard.mp hX).1 hx)) hP.le
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hscore 2

/-- An averaged linear term in the unused or departing score costs
its L² scale times the two private-test L⁴ scales. -/
theorem trial_linear_score_holder {Ω : Type*} (S : Finset Ω)
    (f g score : Ω → ℝ) (R T E : ℝ) (hR : 0 ≤ R) (hT : 0 ≤ T) (hE : 0 ≤ E)
    (hf : (𝔼 x ∈ S, f x ^ 4) ≤ R ^ 4)
    (hg : (𝔼 x ∈ S, g x ^ 4) ≤ T ^ 4)
    (hs : (𝔼 x ∈ S, score x ^ 2) ≤ E ^ 2) :
    |𝔼 x ∈ S, f x * g x * score x| ≤ R * T * E := by
  have hprod : (𝔼 x ∈ S, (f x * g x) ^ 2) ≤ (R * T) ^ 2 := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    simp only [mul_pow]
    have h := expect_mul_sq_le_sq_mul_sq S (fun x => f x ^ 2) (fun x => g x ^ 2)
    simp only [← pow_mul, Nat.reduceMul] at h
    have hnon : 0 ≤ (𝔼 x ∈ S, g x ^ 4) := expect_nonneg fun x _ => by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
      exact sq_nonneg _
    exact (h.trans (mul_le_mul hf hg hnon (by positivity))).trans_eq (by ring)
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [sq_abs, mul_pow]
  exact (expect_mul_sq_le_sq_mul_sq S (fun x => f x * g x) score).trans
    (mul_le_mul hprod hs (expect_nonneg fun _ _ => sq_nonneg _) (by positivity))

end Window.Pairs
