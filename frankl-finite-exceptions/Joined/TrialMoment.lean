module

public import Joined.Trial

@[expose] public section

open Finset

namespace Window.Pairs
noncomputable section

/-- The trial of §32.4 is dominated by the uniform order in both
branches. This applies to nonnegative tests, including tail indicators. -/
theorem trial_expectation_domination {Ω : Type*} (S : Finset Ω) (D f : Ω → ℝ)
    (B : ℝ) (hB : 1 ≤ B) (hD : ∀ x ∈ S, D x ≤ B) (hf : ∀ x ∈ S, 0 ≤ f x) :
    ∑ x ∈ S, trialMass S D x * f x ≤ 2*B*((∑ x ∈ S, f x)/S.card) := by
  by_cases hS : S.Nonempty
  · have hcard : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hS
    calc
      _ ≤ ∑ x ∈ S, (2*B/S.card)*f x := by
        apply sum_le_sum
        intro x hx
        apply mul_le_mul_of_nonneg_right _ (hf x hx)
        unfold trialMass
        split
        · next h =>
          have hd : 0 < trialNormalizer S D := by linarith
          rw [mul_comm (S.card : ℝ), ← div_div]
          apply div_le_div_of_nonneg_right _ hcard.le
          apply (div_le_iff₀ hd).mpr
          exact (hD x hx).trans (by
            nlinarith only [mul_nonneg (show 0 ≤ B by linarith) (show
              0 ≤ trialNormalizer S D + trialNormalizer S D - 1 by linarith)])
        · rw [inv_eq_one_div]
          exact div_le_div_of_nonneg_right (by linarith) hcard.le
      _ = _ := by rw [← mul_sum]; ring
  · simp [not_nonempty_iff_eq_empty.mp hS]

/-- A certified cutoff obtained as the maximum of two independent
weighted trials has its absolute moments bounded by four times the
weight bound times the corresponding uniform-order moment. -/
theorem two_trial_cutoff_moment {Ω : Type*} (S : Finset Ω) (D T : Ω → ℝ)
    (B : ℝ) (h : ℕ) (hS : S.Nonempty) (hB : 1 ≤ B)
    (hD : ∀ x ∈ S, 0 ≤ D x ∧ D x ≤ B) :
    (∑ x ∈ S, ∑ y ∈ S, trialMass S D x * trialMass S D y * |max (T x) (T y)|^h) ≤
      4*B*((∑ x ∈ S, |T x|^h)/S.card) := by
  let m := trialMass S D
  let f (x : Ω) := |T x|^h
  obtain ⟨hm,hmass⟩ := trial_mass_probability S D hS (fun x hx => (hD x hx).1)
  change (∑ x ∈ S, ∑ y ∈ S, m x * m y * |max (T x) (T y)|^h) ≤ _
  calc
    _ ≤ ∑ x ∈ S, ∑ y ∈ S, m x * m y * (f x+f y) := by
      apply sum_le_sum
      intro x hx
      apply sum_le_sum
      intro y hy
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hm x hx) (hm y hy))
      rcases le_total (T x) (T y) with hxy | hyx
      · rw [max_eq_right hxy]
        exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
      · rw [max_eq_left hyx]
        exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
    _ = 2*(∑ x ∈ S, m x*f x) := by
      have hh (x y : Ω) : m x*m y*(f x+f y) = m y*(m x*f x)+m x*(m y*f y) := by ring
      change ∑ x ∈ S, m x = 1 at hmass
      simp only [hh,sum_add_distrib,← sum_mul,← mul_sum,hmass,one_mul,two_mul]
    _ ≤ _ := by
      have hdom := trial_expectation_domination S D f B hB (fun x hx => (hD x hx).2)
        (fun x _ => pow_nonneg (abs_nonneg _) _)
      calc
        _ ≤ 2*(2*B*((∑ x ∈ S, f x)/S.card)) := mul_le_mul_of_nonneg_left hdom (by norm_num)
        _ = _ := by dsimp only [f]; ring

end
end Window.Pairs
