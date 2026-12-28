module

public import Joined.TrialScoreCorrection
public import Joined.TrialUnusedScore

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace Window.Pairs

private theorem mean_sq_bound {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (g : α → ℝ) : (𝔼 x ∈ S, g x) ^ 2 ≤ 𝔼 x ∈ S, g x ^ 2 := by
  simpa only [mul_one, one_pow, expect_const hS] using
    expect_mul_sq_le_sq_mul_sq S g (fun _ => 1)

private theorem disjoint_fourth {α : Type*} [DecidableEq α]
    (M : Finset α) (a b : ℕ) (hab : a + b ≤ M.card) (g : Finset α → ℝ) :
    smean M a (fun X => smean (M \ X) b g ^ 4) ≤ smean M b (fun Y => g Y ^ 4) := by
  calc
    _ ≤ smean M a (fun X => smean (M \ X) b (fun Y => g Y ^ 4)) := by
      refine smean_mono fun X hX hx => ?_
      have hn : ((M \ X).powersetCard b).Nonempty := powersetCard_nonempty.mpr (by
        rw [card_sdiff_of_subset hX, hx]; omega)
      simp only [smean, show (4 : ℕ) = 2 * 2 by decide, pow_mul]
      exact (pow_le_pow_left₀ (sq_nonneg _) (mean_sq_bound _ hn g) 2).trans
        (mean_sq_bound _ hn (fun Y => g Y ^ 2))
    _ = _ := by
      rw [uniform_disjoint_swap M a b (fun _ Y => g Y ^ 4)]
      refine smean_congr fun Y hY hy => smean_const ?_ _
      rw [card_sdiff_of_subset hY, hy]
      omega

/-- Main term after replacing the partner link by its avoiding average. -/
theorem trial_departing_pair_score {α Ω : Type*} [DecidableEq α]
    (other : Finset Ω) (M : Finset α) (a b : ℕ) (hab : a + b ≤ M.card)
    (f g : Ω → Finset α → ℝ) (c : α → ℝ) (hc : ∑ x ∈ M, c x = 0)
    (R T : ℝ) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hf : (𝔼 w ∈ other, smean M a (fun X => f w X ^ 4)) ≤ R ^ 4)
    (hg : (𝔼 w ∈ other, smean M b (fun Y => g w Y ^ 4)) ≤ T ^ 4) :
    |𝔼 w ∈ other, smean M a (fun X =>
      f w X * smean (M \ X) b (g w) * (𝔼 x ∈ X, c x))| ≤
      R * T * Real.sqrt (((a : ℝ) * (M.card - a) / (M.card * (M.card - 1))) *
        (∑ x ∈ M, c x ^ 2) / (a : ℝ)^2) := by
  let V := ((a : ℝ) * (M.card - a) / (M.card * (M.card - 1))) *
    (∑ x ∈ M, c x ^ 2) / (a : ℝ)^2
  have hv : smean M a (fun X => (𝔼 x ∈ X, c x)^2) = V := by
    calc
      _ = smean M a (fun X => ((a : ℝ)^2)⁻¹ * (∑ x ∈ X, c x)^2) := by
        refine smean_congr fun X _ hx => ?_
        rw [expect_eq_sum_div_card, hx, div_pow, div_eq_mul_inv, mul_comm]
      _ = V := by
        rw [smean_mul_left, smean_sq (by omega) hc]
        exact (div_eq_inv_mul _ _).symm
  have hV : 0 ≤ V := hv ▸ smean_nonneg fun _ _ _ => sq_nonneg _
  let S := other ×ˢ M.powersetCard a
  let F (w : Ω × Finset α) := f w.1 w.2
  let G (w : Ω × Finset α) := smean (M \ w.2) b (g w.1)
  let Z (w : Ω × Finset α) := 𝔼 x ∈ w.2, c x
  have hF : (𝔼 w ∈ S, F w ^ 4) ≤ R ^ 4 := by
    unfold S
    rw [expect_product]
    exact hf
  have hG : (𝔼 w ∈ S, G w ^ 4) ≤ T ^ 4 := by
    unfold S
    rw [expect_product]
    exact (expect_le_expect fun w _ => disjoint_fourth M a b hab (g w)).trans hg
  have hZ : (𝔼 w ∈ S, Z w ^ 2) ≤ Real.sqrt V ^ 2 := by
    unfold S
    rw [expect_product, Real.sq_sqrt hV]
    by_cases ho : other.Nonempty
    · exact expect_le ho fun _ _ => hv.le
    · simp only [not_nonempty_iff_eq_empty.mp ho, expect_empty]
      exact hV
  have h := trial_linear_score_holder S F G Z R T _ hR hT (Real.sqrt_nonneg _) hF hG hZ
  unfold S at h
  rw [expect_product] at h
  exact h

end Window.Pairs
