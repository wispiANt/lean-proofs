module

public import Mathlib.Analysis.MeanInequalities

@[expose] public section

/-! Sections 4–5. Use AM–GM on the individual refusal probabilities.
This gives the same early bound as partitioning by the earliest refusal,
without constructing a measurable tie-breaking rule for that refusal. -/
open Finset
noncomputable section
namespace TwoColours

lemma survival_amgm {ι : Type} (D : Finset ι) (u : ι → ℝ) (hu : ∀ i ∈ D, 0 ≤ u i)
    (hd : D.Nonempty) :
    ∏ i ∈ D, u i ≤ (∑ i ∈ D, u i^D.card) / D.card := by
  have hp : (0:ℝ) < D.card := by exact_mod_cast card_pos.mpr hd
  have h := Real.geom_mean_le_arith_mean_weighted D (fun _ => (D.card:ℝ)⁻¹)
    (fun i => u i ^ D.card) (fun _ _ => by positivity)
    (by rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ hp.ne'])
    (fun i hi => pow_nonneg (hu i hi) _)
  rw [div_eq_inv_mul,mul_sum]
  refine le_trans (le_of_eq (prod_congr rfl ?_)) h
  intro i hi
  exact (Real.pow_rpow_inv_natCast (hu i hi) (card_pos.mpr hd).ne').symm

/-- y and z are the survival probabilities at the root and at the
cutoff. Only the excess above z is charged with M replaced by one.
For D = ∅, both powers are one and the sum is empty. -/
theorem cutoff_bound {ι : Type} (D : Finset ι) (u : ι → ℝ) (hu : ∀ i ∈ D, 0 ≤ u i)
    {M R : ℝ} (hm : M ∈ Set.Icc (0:ℝ) 1) (hr : 0 ≤ R) (y z : ℝ) :
    (∏ i ∈ D, u i) * (1+R*M) ≤
      y^D.card + R*M*z^D.card +
      ∑ i ∈ D, ((u i^D.card-y^D.card) + R*max 0 (u i^D.card-z^D.card)) / D.card := by
  rcases D.eq_empty_or_nonempty with h | h
  · simp [h]
  have hp : (0:ℝ) < D.card := by exact_mod_cast card_pos.mpr h
  have h1 := mul_le_mul_of_nonneg_right (survival_amgm D u hu h)
    (add_nonneg zero_le_one (mul_nonneg hr hm.1))
  refine h1.trans ?_
  rw [← sum_div,div_mul_eq_mul_div,sum_mul]
  rw [add_div' _ _ _ hp.ne',div_le_div_iff_of_pos_right hp]
  rw [mul_comm (y^D.card + _),← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h2 : M*(u i^D.card-z^D.card) ≤ max 0 (u i^D.card-z^D.card) := by
    rcases le_total (u i^D.card-z^D.card) 0 with hl | hl
    · exact (mul_nonpos_of_nonneg_of_nonpos hm.1 hl).trans (le_max_left _ _)
    · exact (mul_le_of_le_one_left hl hm.2).trans (le_max_right _ _)
  linarith only [mul_le_mul_of_nonneg_left h2 hr]

end TwoColours
