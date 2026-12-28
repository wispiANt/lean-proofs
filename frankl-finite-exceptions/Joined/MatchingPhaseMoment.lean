module

public import Joined.MatchingActiveMoment

@[expose] public section

open Finset

namespace WindowRanks

open Classical in
/-- The one- and two-pair inclusion bounds yield a moment constant
independent of the row count and of the number of matched pairs. -/
theorem matching_phase_mass_second_moment {Ω I : Type*}
    [Fintype Ω] [Fintype I] [DecidableEq I]
    (w : Ω → ℝ) (Active : Ω → I → Prop) (q : I → ℝ) (r A B C : ℝ)
    (hr : 0 < r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hq : ∀ x, q x ∈ Set.Icc 0 1) (hEnergy : ∑ x, q x ≤ C*r)
    (hSingle : ∀ i, (∑ x, if Active x i then w x else 0) ≤ A/r)
    (hPair : ∀ i j, i ≠ j → (∑ x, if Active x i ∧ Active x j then w x else 0) ≤ B/r^2) :
    ∑ x, w x * (∑ i, if Active x i then q i else 0)^2 ≤ A*C+B*C^2 := by
  classical
  have hSq : (∑ i, (q i)^2) ≤ C*r := by
    refine (sum_le_sum fun i _ => ?_).trans hEnergy
    have H := mul_le_mul_of_nonneg_left (hq i).2 (hq i).1
    nlinarith only [H]
  have hSqSum : (∑ i, q i)^2 ≤ (C*r)^2 :=
    pow_le_pow_left₀ (sum_nonneg fun i _ => (hq i).1) hEnergy 2
  refine (active_mass_second_moment w Active q (A/r) (B/r^2)
    (fun i => (hq i).1) (by positivity) hSingle hPair).trans ?_
  calc
    _ ≤ A/r*(C*r)+B/r^2*(C*r)^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hSq (by positivity))
        (mul_le_mul_of_nonneg_left hSqSum (by positivity))
    _ = _ := by field_simp [hr.ne']

end WindowRanks
