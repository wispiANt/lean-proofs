module

public import Joined.Location.HomogeneousCorollary

@[expose] public section

namespace Window.Location

open Finset Filter

private theorem mean_mono_of_mem {α : Type*} {s : Finset α} {f g : α → ℝ}
    (h : ∀ X ∈ s, f X ≤ g X) : expectation s f ≤ expectation s g := by
  exact div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

private theorem mean_sub {α : Type*} (s : Finset α) (f g : α → ℝ) :
    expectation s (fun X => f X-g X) = expectation s f-expectation s g := by
  simp only [expectation,sum_sub_distrib,sub_div]

/-- One-sided domination by the homogeneous test transfers both the
weighted disagreement and the lower tail. -/
theorem dominated_precision_estimates {α : Type*} [DecidableEq α] (s : Finset α)
    (f g v : α → ℝ) (h : ∀ X ∈ s, f X ≤ g X) (δ : ℝ) :
    expectation s (fun X => |f X-(if 0 ≤ v X then 1 else 0)| *min 1 |v X|) ≤
      expectation s (fun X => |g X-(if 0 ≤ v X then 1 else 0)| *min 1 |v X|)+
        (expectation s g-expectation s f) ∧
    expectation s (fun X => if v X < -δ then f X else 0) ≤
      expectation s (fun X => if v X < -δ then g X else 0) := by
  constructor
  · have hb (X : α) (hX : X ∈ s) :
        |f X-(if 0 ≤ v X then 1 else 0)| *min 1 |v X| ≤
          |g X-(if 0 ≤ v X then 1 else 0)| *min 1 |v X|+(g X-f X) := by
      let H : ℝ := if 0 ≤ v X then 1 else 0
      have h₀ : 0 ≤ min 1 |v X| := le_min (by norm_num) (abs_nonneg _)
      have h₁ : min 1 |v X| ≤ 1 := min_le_left _ _
      have habs : |f X-H| ≤ |g X-H|+(g X-f X) := by
        simpa only [abs_sub_comm (f X) (g X), abs_of_nonneg (sub_nonneg.mpr (h X hX)),
          add_comm (g X-f X)] using abs_sub_le (f X) (g X) H
      calc
        _ ≤ (|g X-H|+(g X-f X))*min 1 |v X| := mul_le_mul_of_nonneg_right habs h₀
        _ = |g X-H| *min 1 |v X|+(g X-f X)*min 1 |v X| := add_mul ..
        _ ≤ _ := add_le_add_right (mul_le_of_le_one_right (sub_nonneg.mpr (h X hX)) h₁) _
    have hh := mean_mono_of_mem hb
    simpa only [expectation,sum_add_distrib,sum_sub_distrib,add_div,sub_div] using hh
  · apply mean_mono_of_mem
    intro X hX
    split
    · exact h X hX
    · exact le_rfl

/-- The weighted error and the small-ball probability control ordinary
disagreement, with the exact loss at a chosen threshold. -/
theorem precision_disagreement_cut {α : Type*} [DecidableEq α] (s : Finset α)
    (f v : α → ℝ) (hf : ∀ X ∈ s, 0 ≤ f X ∧ f X ≤ 1)
    (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) :
    expectation s (fun X => |f X-(if 0 ≤ v X then 1 else 0)|) ≤
      expectation s (fun X => |f X-(if 0 ≤ v X then 1 else 0)| *min 1 |v X|)/t+
      density s (fun X => |v X| ≤ t) := by
  let A (X : α) := |f X-(if 0 ≤ v X then 1 else 0)|
  have hpoint (X : α) (hX : X ∈ s) :
      A X ≤ A X*min 1 |v X|/t+(if |v X| ≤ t then (1:ℝ) else 0) := by
    by_cases h : |v X| ≤ t
    · rw [ite_eq_left h]
      have hA : A X ≤ 1 := by
        unfold A
        split
        · rw [abs_of_nonpos (sub_nonpos.mpr (hf X hX).2)]; linarith [(hf X hX).1]
        · rw [sub_zero,abs_of_nonneg (hf X hX).1]; exact (hf X hX).2
      exact hA.trans (le_add_of_nonneg_left (div_nonneg
        (mul_nonneg (abs_nonneg _) (le_min zero_le_one (abs_nonneg _))) ht.le))
    · rw [ite_eq_right h,add_zero]
      exact (le_div_iff₀ ht).2 (mul_le_mul_of_nonneg_left
        (le_min ht₁ (le_of_lt (lt_of_not_ge h))) (abs_nonneg _))
  have hmean := mean_mono_of_mem hpoint
  have hDensity : (∑ X ∈ s, if |v X| ≤ t then (1:ℝ) else 0) =
      ((s.filter (fun X => |v X| ≤ t)).card:ℝ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simpa only [A,expectation,density,sum_add_distrib,← sum_div,add_div,div_div,
    hDensity,mul_comm t (s.card:ℝ)] using hmean

end Window.Location
