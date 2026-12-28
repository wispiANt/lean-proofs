module

public import Joined.ClippedCutoff
public import Joined.FirstStopError
public import Joined.FirstStopSampleReplacement

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The rank shift is the sum of the differences of the two reference
survival indicators over any interval containing both endpoints. -/
theorem first_stop_rank_shift_sum (lo hi i : ℤ) (hlo : lo ≤ min 0 i) (hhi : max 0 i ≤ hi) :
    (∑ z ∈ Ioc lo hi, ((if z-i ≤ 0 then (1 : ℝ) else 0) -
      (if z ≤ 0 then 1 else 0))) = (i : ℝ) := by
  have hI := cutoff_as_survival_sum lo hi i (le_trans hlo (min_le_right _ _)) ((le_max_right _ _).trans hhi)
  have h0 := cutoff_as_survival_sum lo hi 0 (le_trans hlo (min_le_left _ _)) ((le_max_left _ _).trans hhi)
  simp only [Int.cast_zero] at h0
  rw [sum_sub_distrib]
  simp only [sub_nonpos]
  linarith only [hI,h0]

/-- The stopped field at a fixed first-stop realization differs from the
stop by at most the sum of the conditional aggregate discrepancies. -/
theorem first_stop_field_discrepancy (lo hi i : ℤ) (hlo : lo ≤ min 0 i) (hhi : max 0 i ≤ hi)
    (H Q : ℤ → ℝ) :
    |(i : ℝ) -
      ∑ z ∈ Ioc lo hi,
        ((H z-(if z ≤ 0 then 1 else 0))-(Q (z-i)-(if z-i ≤ 0 then 1 else 0)))| ≤
      ∑ z ∈ Ioc lo hi, |H z-Q (z-i)| := by
  nth_rewrite 1 [← first_stop_rank_shift_sum lo hi i hlo hhi]
  rw [← sum_sub_distrib]
  have h (z : ℤ) : ((if z-i ≤ 0 then (1 : ℝ) else 0)-(if z ≤ 0 then 1 else 0)) -
      ((H z-(if z ≤ 0 then 1 else 0))-(Q (z-i)-(if z-i ≤ 0 then 1 else 0))) =
        Q (z-i)-H z := by ring
  simp only [h]
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  exact sum_congr rfl fun _ _ => abs_sub_comm _ _

/-- The expectation of the stopped-field error is bounded by summing
the discrepancy contributions over all pairs of stopping and aggregate
ranks. -/
theorem expected_first_stop_field_discrepancy {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (T : Ω → ℤ) (J : Finset ℤ)
    (lo hi : ℤ) (hlo : ∀ x, lo ≤ min 0 (T x)) (hhi : ∀ x, max 0 (T x) ≤ hi)
    (hJ : ∀ x, T x ∈ J) (H Q : ℤ → ℤ → Ω → ℝ) :
    (∑ x, w x*|(T x : ℝ) -
      ∑ z ∈ Ioc lo hi,
        ((H (T x) z x-(if z ≤ 0 then 1 else 0))-
          (Q (T x) (z-T x) x-(if z-T x ≤ 0 then 1 else 0)))|) ≤
    ∑ p ∈ J ×ˢ Ioc lo hi, ∑ x, if T x = p.1 then w x*|H p.1 p.2 x-Q p.1 (p.2-p.1) x| else 0 := by
  classical
  have hSelect (x : Ω) (z : ℤ) :
      (∑ i ∈ J, if T x = i then w x*|H i z x-Q i (z-i) x| else 0) =
        w x*|H (T x) z x-Q (T x) (z-T x) x| := by
    rw [sum_eq_single_of_mem (T x) (hJ x)]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (first_stop_field_discrepancy lo hi (T x) (hlo x) (hhi x) (fun j => H (T x) j x)
      (fun j => Q (T x) j x)) (hw x)).trans_eq ?_
  rw [sum_product,sum_comm]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_comm]
  exact sum_congr rfl fun x _ => (hSelect x z).symm

end WindowRanks
