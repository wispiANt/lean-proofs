module

public import Joined.TrialDeparting
public import Joined.TrialSharedPairCorrection

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace Window.Pairs

/-- A real product mode of the shared-label term, before division by P.
The first summand pays for conditioning the partner on the mark.
The second pays for the mean of the mark within the first row. -/
theorem trial_marked_score_mode {α Ω : Type*} [DecidableEq α]
    (other : Finset Ω) (M : Finset α) (a k : ℕ) (hk : 0 < k) (hroom : a + 2 * k ≤ M.card)
    (f g : Ω → Finset α → ℝ) (c : α → ℝ) (hc : ∑ x ∈ M, c x = 0)
    (L R T U V : ℝ) (hL : 0 ≤ L) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hbound : ∀ x ∈ M, |c x| ≤ L)
    (hf : (𝔼 w ∈ other, smean M (a+1) (fun X => f w X ^ 2)) ≤ R ^ 2)
    (hg : (𝔼 w ∈ other, smean M k (fun Y => g w Y ^ 2)) ≤ T ^ 2)
    (hf4 : (𝔼 w ∈ other, smean M (a+1) (fun X => f w X ^ 4)) ≤ U ^ 4)
    (hg4 : (𝔼 w ∈ other, smean M k (fun Y => g w Y ^ 4)) ≤ V ^ 4) :
    let n : ℝ := ↑(a+1 : ℕ)
    |𝔼 w ∈ other, smean M (a+1) (fun X => 𝔼 x ∈ X, f w X * c x *
      smean (M \ X) (k-1) (fun Y => g w (insert x Y)))| ≤
      R * T * (L * (2 / Real.sqrt k)) +
      U * V * Real.sqrt ((n * (M.card - n) / (M.card * (M.card - 1))) *
        (∑ x ∈ M, c x ^ 2) / n^2) := by
  intro n
  have he := trial_shared_pair_score_correction other M a k hk hroom f g c 1 L R T
    zero_lt_one hL hR hT hbound hf hg
  simp only [div_one] at he
  have hm := trial_departing_pair_score other M (a+1) k (by omega) f g c hc U V hU hV hf4 hg4
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add he hm))
  congr 1
  rw [← expect_add_distrib]
  refine expect_congr rfl fun w _ => ?_
  rw [← smean_add]
  refine smean_congr fun X _ _ => ?_
  rw [mul_expect, ← expect_add_distrib]
  refine expect_congr rfl fun x _ => ?_
  ring

end Window.Pairs
