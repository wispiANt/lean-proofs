module

public import Joined.Window.Ranks

@[expose] public section

open Finset

namespace Window.Recover

/-- Every row is counted at exactly one integer rank at a fixed cut. -/
theorem sum_over_ranks {a : Parameters} (b : Split a)
    {M : Type*} [AddCommMonoid M] (f : Row a.n → M) :
    (∑ k ∈ range (a.d+1), ∑ X ∈ b.rank ((k : ℤ)-b.K), f X) =
      ∑ X ∈ slice a.n a.d, f X := by
  classical
  have h (X : Row a.n) (hX : X ∈ slice a.n a.d) : prefixCount b.m X ∈ range (a.d+1) := by
    rw [mem_range]
    have h := card_le_card (show X ∩ initialSegment a.n b.m ⊆ X from inter_subset_left)
    rw [mem_slice.mp hX] at h
    exact Nat.lt_succ_of_le h
  have he (k : ℕ) : b.rank ((k : ℤ)-b.K) = (slice a.n a.d).filter (fun X => prefixCount b.m X=k) := by
    apply Finset.ext
    intro X
    change X ∈ (slice a.n a.d).filter (fun X => ((prefixCount b.m X : ℕ) : ℤ)-b.K=(k : ℤ)-b.K) ↔ _
    rw [Finset.mem_filter,Finset.mem_filter]
    constructor
    · rintro ⟨hX,hO⟩
      exact ⟨hX,by omega⟩
    · rintro ⟨hX,hO⟩
      exact ⟨hX,by rw [hO]⟩
  simp_rw [he]
  exact sum_fiberwise_of_maps_to h f

/-- Convert conditional rank probabilities to an exact whole-slice sum
using the checked rank weights. Empty ranks contribute zero. -/
theorem event_count_over_ranks {a : Parameters} (b : Split a)
    (P : Row a.n → Prop) [DecidablePred P] :
    (((slice a.n a.d).filter P).card : ℝ) / (slice a.n a.d).card =
      ∑ k ∈ range (a.d+1),
        (b.W ((k : ℤ)-b.K)) * density (b.rank ((k : ℤ)-b.K)) P := by
  classical
  have hC : (((slice a.n a.d).filter P).card : ℝ) =
      ∑ k ∈ range (a.d+1), (((b.rank ((k : ℤ)-b.K)).filter P).card : ℝ) := by
    have h := sum_over_ranks b (fun X => if P X then (1 : ℝ) else 0)
    simp_rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
    exact h.symm
  rw [hC, sum_div]
  refine sum_congr rfl fun k _ => ?_
  let R := b.rank ((k : ℤ)-b.K)
  by_cases h : R.card=0
  · have hR : R=∅ := card_eq_zero.mp h
    change ((R.filter P).card : ℝ) / (slice a.n a.d).card =
      ((R.card : ℝ)/(slice a.n a.d).card) * density R P
    rw [hR]
    simp [density]
  · have hR : (R.card : ℝ) ≠ 0 := by exact_mod_cast h
    change ((R.filter P).card : ℝ) / (slice a.n a.d).card =
      ((R.card : ℝ)/(slice a.n a.d).card) * density R P
    unfold density
    rw [div_mul_div_comm]
    rw [show (R.card : ℝ)*((R.filter P).card : ℝ) = (R.filter P).card*(R.card : ℝ) by ring]
    rw [mul_div_mul_right _ _ hR]

end Window.Recover
