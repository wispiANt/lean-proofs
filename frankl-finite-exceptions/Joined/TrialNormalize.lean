module

public import Joined.Trial

@[expose] public section

open Finset

namespace Window.Pairs
noncomputable section

/-- §32.6(2). The normalized probability and the unnormalized
signed mass differ by at most the normalization error times the
rank-deviation probability, including the uniform fallback branch. -/
theorem trial_normalization_error {Ω : Type*}
    (S : Finset Ω) (D : Ω → ℝ) (hS : S.Nonempty)
    (B : ℝ) (hB : 1 ≤ B) (hb : ∀ x ∈ S, 0 ≤ D x ∧ D x ≤ B)
    (g : Ω → Bool) (I : Bool) :
    let σ (x : Ω) : ℝ := (if g x then 1 else 0) - (if I then 1 else 0)
    |(∑ x ∈ S, trialMass S D x * σ x) -
      (∑ x ∈ S, D x * σ x) / S.card| ≤
      2 * B * |trialNormalizer S D - 1| * ((∑ x ∈ S, |σ x|) / S.card) := by
  let σ (x : Ω) : ℝ := (if g x then 1 else 0) - (if I then 1 else 0)
  let N : ℝ := S.card
  let d := trialNormalizer S D
  have hN : 0 < N := by
    change 0 < (S.card : ℝ)
    exact_mod_cast card_pos.mpr hS
  change |(∑ x ∈ S, trialMass S D x * σ x) - (∑ x ∈ S, D x * σ x) / N| ≤ _
  have he (x : Ω) (hx : x ∈ S) :
      |trialMass S D x - D x / N| ≤ (2 * B * |d - 1|) / N := by
    by_cases h : 1 ≤ d + d
    · have hd : 0 < d := by linarith
      have hp : trialMass S D x = D x / (N * d) := ite_eq_left h
      have ht : 0 ≤ D x := (hb x hx).1
      rw [hp, show D x / (N * d) - D x / N = D x * (1 - d) / (N * d) by
        field_simp [hN.ne', hd.ne']]
      rw [abs_div, abs_mul, abs_of_nonneg ht, abs_of_pos (mul_pos hN hd),
        abs_sub_comm (1 : ℝ) d, mul_comm N d, ← div_div]
      apply div_le_div_of_nonneg_right _ hN.le
      apply (div_le_iff₀ hd).2
      have h' : D x ≤ 2 * B * d := by
        nlinarith only [(hb x hx).2, mul_nonneg (show 0 ≤ B by linarith) (show 0 ≤ d + d - 1 by linarith)]
      have hh := mul_le_mul_of_nonneg_right h' (abs_nonneg (d - 1))
      linarith only [show D x * |d - 1| ≤ (2 * B * |d - 1|) * d by convert hh using 1; ring]
    · have hp : trialMass S D x = N⁻¹ := ite_eq_right h
      rw [hp, show N⁻¹ - D x / N = (1 - D x) / N by ring, abs_div, abs_of_pos hN]
      apply div_le_div_of_nonneg_right _ hN.le
      have ht : 0 ≤ D x := (hb x hx).1
      have hd : 1 / 2 ≤ |d - 1| := by
        rw [abs_of_nonpos (by linarith)]
        linarith
      exact (abs_le.mpr ⟨by linarith [(hb x hx).2], by linarith⟩ : |1 - D x| ≤ B).trans
        (by nlinarith [mul_nonneg (show 0 ≤ B by linarith) (show 0 ≤ |d - 1| - 1/2 by linarith)])
  rw [Finset.sum_div, ← sum_sub_distrib]
  simp_rw [show ∀ x, trialMass S D x * σ x - D x * σ x / N =
    (trialMass S D x - D x / N) * σ x by intro x; ring]
  calc
    _ ≤ ∑ x ∈ S, |(trialMass S D x - D x / N) * σ x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ S, ((2 * B * |d - 1|) / N) * |σ x| := by
      apply sum_le_sum
      intro x hx
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (he x hx) (abs_nonneg _)
    _ = _ := by rw [← mul_sum]; change _ = 2 * B * |d - 1| * ((∑ x ∈ S, |σ x|) / N); ring

end
end Window.Pairs
