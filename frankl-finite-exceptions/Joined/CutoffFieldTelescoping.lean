module

public import Joined.IntegerMerger

@[expose] public section

open Finset

namespace WindowRanks

private theorem integer_backward_sum (lo hi : ℤ) (h : lo ≤ hi) (F : ℤ → ℝ) :
    (∑ j ∈ Ioc lo hi, (F j - F (j-1))) = F hi - F lo := by
  have hInterval : Ioc lo hi = Icc (lo+1) hi := by
    ext x
    simp only [mem_Ioc,mem_Icc]
    omega
  rw [hInterval,integer_interval_as_range]
  have hn : (hi + 1 - (lo + 1)).toNat = (hi - lo).toNat := by
    congr 1
    omega
  rw [hn]
  have hEnds : lo + (((hi - lo).toNat : ℕ) : ℤ) = hi := by
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ hi-lo)]
    omega
  have hStep (i : ℕ) : F (lo + 1 + (i : ℤ)) - F (lo + 1 + (i : ℤ) - 1) =
      F (lo + ((i+1 : ℕ) : ℤ)) - F (lo + (i : ℤ)) := by
    push_cast
    congr 1 <;> congr 1 <;> omega
  simp only [hStep]
  have H := sum_range_sub (fun i : ℕ => F (lo + (i : ℤ))) (hi-lo).toNat
  simpa only [hEnds,Nat.cast_zero,add_zero] using H

/-- The exact stopped-field identity in §24.3(2), valid for a
different field value at each rank of the observed chain. -/
theorem cutoff_times_field_telescope (lo hi x : ℤ) (hlo : lo ≤ x) (hhi : x ≤ hi)
    (hlo₀ : lo ≤ 0) (hhi₀ : 0 ≤ hi) (F : ℤ → ℝ) :
    (x : ℝ) * F x =
      ∑ i ∈ Ioc lo hi, ((if i ≤ x then (1 : ℝ) else 0) - (if i ≤ 0 then 1 else 0)) *
        ((i : ℝ) * F i - ((i-1 : ℤ) : ℝ) * F (i-1)) := by
  classical
  let G (i : ℤ) := (i : ℝ) * F i
  change G x = ∑ i ∈ Ioc lo hi,
    ((if i ≤ x then (1 : ℝ) else 0) - (if i ≤ 0 then 1 else 0)) * (G i-G (i-1))
  have H (y : ℤ) (hY : y ≤ hi) :
      (Ioc lo hi).filter (fun i => i ≤ y) = Ioc lo y := by
    ext i
    simp only [mem_filter,mem_Ioc]
    omega
  simp_rw [sub_mul ((if _ then (1 : ℝ) else 0)) ((if _ then 1 else 0))]
  rw [sum_sub_distrib]
  simp only [ite_mul,one_mul,zero_mul,← sum_filter]
  rw [H x hhi,H 0 hhi₀,integer_backward_sum lo x hlo,integer_backward_sum lo 0 hlo₀]
  simp [G]

/-- Summing the rankwise correlation costs controls the expected
difference between the stopped field and the central field. -/
theorem expected_stopped_field_error {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (X : Ω → ℤ) (F : ℤ → Ω → ℝ) (e : ℤ → ℝ) (lo hi : ℤ)
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi) (hX : ∀ a, X a ∈ Icc lo hi)
    (hError : ∀ i ∈ Ioc lo hi, |∑ a, w a *
      ((if i ≤ X a then (1 : ℝ) else 0) - (if i ≤ 0 then 1 else 0)) *
      ((i : ℝ) * (F i a - F 0 a) - ((i-1 : ℤ) : ℝ) * (F (i-1) a - F 0 a))| ≤ e i) :
    |∑ a, w a * (X a : ℝ) * (F (X a) a - F 0 a)| ≤ ∑ i ∈ Ioc lo hi, e i := by
  classical
  let term (i : ℤ) (a : Ω) :=
    ((if i ≤ X a then (1 : ℝ) else 0) - (if i ≤ 0 then 1 else 0)) *
      ((i : ℝ) * (F i a - F 0 a) - ((i-1 : ℤ) : ℝ) * (F (i-1) a - F 0 a))
  have he (a : Ω) : (X a : ℝ) * (F (X a) a - F 0 a) =
      ∑ i ∈ Ioc lo hi, term i a :=
    cutoff_times_field_telescope lo hi (X a) (mem_Icc.mp (hX a)).1 (mem_Icc.mp (hX a)).2
      hlo hhi (fun i => F i a - F 0 a)
  simp_rw [mul_assoc, he, mul_sum]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  simpa only [term,mul_assoc] using hError i hi

end WindowRanks
