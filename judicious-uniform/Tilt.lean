module

public import Scaled

@[expose] public section

open Finset TwoColours
namespace AllColours

/-- The asymptotic problem needs no discount. With λ = 1, E y ≤ 1
implies E H ≥ 1. Zero multiplier outcomes cannot supply the witness. -/
theorem select {ι : Type} (A : Finset ι) (μ y H cost : ι → ℝ)
    {t : ℝ} (ht : 1 ≤ t) (hp : ∀ i ∈ A, 0 ≤ μ i) (hm : ∑ i ∈ A, μ i = 1)
    (hn : ∀ i ∈ A, 0 ≤ H i) (hl : ∀ i ∈ A, t-(t-1)*y i ≤ H i)
    (hy : ∑ i ∈ A, μ i*y i ≤ 1) (hc : ∑ i ∈ A, μ i*(H i*cost i) ≤ 1) :
    ∃ i ∈ A, 0 < H i ∧ cost i ≤ 1 := by
  have h : 1 ≤ ∑ i ∈ A, μ i*H i := by
    calc
      _ ≤ (∑ i ∈ A, μ i)*t - (t-1)*(∑ i ∈ A, μ i*y i) := by
        rw [hm]
        nlinarith
      _ = ∑ i ∈ A, μ i*(t-(t-1)*y i) := by
        rw [sum_mul,mul_sum,← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hl i hi) (hp i hi)
  obtain ⟨j,hj,hj'⟩ : ∃ j ∈ A, 0 < μ j * H j := by
    by_contra! h0
    exact not_lt_of_ge (sum_nonpos h0) (zero_lt_one.trans_le h)
  by_contra! bad
  refine (not_lt_of_ge (hc.trans h)) (sum_lt_sum ?_ ?_)
  · intro i hi
    apply mul_le_mul_of_nonneg_left _ (hp i hi)
    rcases (hn i hi).eq_or_lt with he | he
    · rw [← he,zero_mul]
    exact le_mul_of_one_le_right he.le (bad i hi he).le
  · have hH := pos_of_mul_pos_right hj' (hp j hj)
    refine ⟨j,hj,?_⟩
    rw [← mul_assoc]
    exact lt_mul_of_one_lt_right hj' (bad j hj hH)

variable {V : Type} [DecidableEq V] {r : ℕ} {a b : ℝ} {T : Family V} {w : Finset V → ℝ}

/-- Empty trace small enough to use the all-blue hub assignment. -/
theorem endpoint (ha : 0 < a) (hb : 0 < b) (ht : ∀ S ∈ T, S.card < r)
    (hm : 0 < ∑ S ∈ T, w S)
    (he : ∅ ∈ T → w ∅ ≤ a^r * ∑ S ∈ T, w S) :
    Paid r T (scale r a (∑ S ∈ T, w S) w) (scale r b (∑ S ∈ T, w S) w) := by
  refine ⟨fun _ => 0,1,fun _ => by simp,?_,Or.inl ⟨fun _ => Or.inl rfl,by simp,?_⟩⟩
  · rw [red,cancel _ _ _ _ ha hm,div_le_iff₀ (by positivity),one_mul,traceLoad]
    have van (S : Finset V) (hs : S ≠ ∅) :
        w S * ((∏ _i ∈ S, (0:ℝ)) * 1^(r-S.card)) = 0 := by
      obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp hs
      rw [prod_eq_zero hi (by rfl),zero_mul,mul_zero]
    by_cases hh : ∅ ∈ T
    · rw [sum_eq_single_of_mem ∅ hh (fun S _ hs => van S hs)]
      simpa using he hh
    · rw [sum_eq_zero (fun S hS => van S (by rintro rfl; contradiction))]
      positivity
  · rw [blu,cancel _ _ _ _ hb hm,sub_self]
    have zero : traceLoad r T w (blue (fun _ => 0)) 0 = 0 :=
      sum_eq_zero fun S hS => by rw [zero_pow (Nat.sub_pos_of_lt (ht S hS)).ne',mul_zero,mul_zero]
    rw [zero,zero_div]
    exact zero_le_one

end AllColours
