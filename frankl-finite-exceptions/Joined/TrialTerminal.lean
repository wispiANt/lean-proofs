module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Tactic
public import Joined.Finite

@[expose] public section

open Finset
open scoped BigOperators
namespace Window.Pairs

private theorem off_support (T i : ℤ) (hi : i ∉ cutoffSupport T) :
    cutoffDifference T i = 0 := by
  simp only [cutoffSupport, mem_Ioc] at hi
  unfold cutoffDifference baseline
  split_ifs <;> first | omega | norm_num

/-- The two private cutoffs may have different supports for every
outcome. Summing over the common clip adds only zero terms. -/
theorem trial_terminal_private_sum {Ω : Type*} (S : Finset Ω)
    (I J : Finset ℤ) (T U : Ω → ℤ) (φ : Ω → ℤ → ℝ)
    (hT : ∀ w ∈ S, cutoffSupport (T w) ⊆ I)
    (hU : ∀ w ∈ S, cutoffSupport (U w) ⊆ J) :
    let D (w : Ω) (i : ℤ) := φ w i - φ w (i-1)
    (∑ i ∈ I, 𝔼 w ∈ S, cutoffDifference (T w) i * D w i) +
    (∑ j ∈ J, 𝔼 w ∈ S, cutoffDifference (U w) j * D w j) +
    (∑ i ∈ I, ∑ j ∈ J, 𝔼 w ∈ S, cutoffDifference (T w) i * cutoffDifference (U w) j *
      (D w (i+j) - D w (i+j-1))) =
    𝔼 w ∈ S, (φ w (T w + U w) - φ w 0) := by
  intro D
  simp only [← expect_sum_comm, ← expect_add_distrib]
  refine expect_congr rfl fun w hw => ?_
  rw [← split_primitive_telescope (T w) (U w) (φ w)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact (sum_subset (hT w hw) (f := fun i => cutoffDifference (T w) i * D w i)
      (fun i _ hi => by rw [off_support _ _ hi, zero_mul])).symm
  · exact (sum_subset (hU w hw) (f := fun i => cutoffDifference (U w) i * D w i)
      (fun i _ hi => by rw [off_support _ _ hi, zero_mul])).symm
  · let F (i j : ℤ) := cutoffDifference (T w) i * cutoffDifference (U w) j *
        (D w (i+j) - D w (i+j-1))
    change (∑ i ∈ I, ∑ j ∈ J, F i j) = _
    rw [← sum_subset (hT w hw) (f := fun i => ∑ j ∈ J, F i j)
      (fun i _ hi => by simp only [F, off_support _ _ hi, zero_mul, sum_const_zero])]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_subset (hU w hw) (f := F i)
      (fun j _ hj => by simp only [F, off_support _ _ hj, mul_zero, zero_mul])]
    refine sum_congr rfl fun j _ => ?_
    unfold F D
    rw [show i+j-1-1 = i+j-2 by omega]

end Window.Pairs
