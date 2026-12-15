module

public import Brualdi.Transfer.Uniform

@[expose] public section

namespace BipartiteFeedback

open Finset

private theorem scalar_agreement {r c : ℕ} (hr : 0 < r) (hc : 0 < c)
    (A B : Board r c) :
    (∑ x, (colAgree A B x : ℝ))^2 / (4*(r : ℝ)*c) ≤
    (∑ x, (colAgree A B x : ℝ)^2) / (4*(r : ℝ)) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin c => (1 : ℝ))
    (fun x => (colAgree A B x : ℝ))
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ 4*(r : ℝ) by positivity)]

/-- For every positive tolerance, a single threshold on the larger dimension
works for all aspect ratios and all pairs of boards with the same margins. -/
theorem asymptotic_interchange (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (r c : ℕ), 0 < r → 0 < c → N ≤ max r c →
      ∀ A B : Board r c, SameMargins A B →
      ∃ n, SwitchPath A B n ∧ (∀ j, SwitchPath A B j → n ≤ j) ∧
        (n : ℝ) ≤ (r : ℝ)*c/4 -
          max ((∑ x, (colAgree A B x : ℝ)^2)/(4*(r : ℝ)))
              ((∑ i, (rowAgree A B i : ℝ)^2)/(4*(c : ℝ))) + ε*r*c ∧
        (n : ℝ) ≤ (r : ℝ)*c/4 - (∑ x, (colAgree A B x : ℝ))^2/(4*(r : ℝ)*c) +
          ε*r*c := by
  refine ⟨⌈((1 / ε)^2)^2⌉₊, ?_⟩
  intro r c hr hc hN A B h
  obtain ⟨n, hn, hmin, hb⟩ := uniform_interchange hr hc A B h
  have hN' : ((1 / ε)^2)^2 ≤ max (r : ℝ) c :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hroot := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hN')
  rw [Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (by positivity)] at hroot
  have hε' := (div_le_iff₀ hε).mp hroot
  have herr : (r : ℝ)*c / Real.sqrt (Real.sqrt (max (r : ℝ) c)) ≤ ε*r*c := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hε' (show 0 ≤ (r : ℝ)*c by positivity)]
  have h₁ := hb.trans (add_le_add le_rfl herr)
  refine ⟨n, hn, hmin, h₁, h₁.trans ?_⟩
  exact add_le_add (sub_le_sub_left ((scalar_agreement hr hc A B).trans (le_max_left _ _)) _) le_rfl

end BipartiteFeedback
