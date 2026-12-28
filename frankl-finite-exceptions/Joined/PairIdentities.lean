module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

/-- The finite summation by parts used in (24.1), at a fixed second offset.
`step i` is the first difference of the test at the preceding total rank. -/
theorem merger_summation (n : ℕ) (step disjoint overlap independent : ℕ → ℝ)
    (hfirst : overlap 0 = independent 0) (hlast : overlap n = independent n) :
    (∑ i ∈ range n, step (i + 1) *
      (disjoint i - overlap (i + 1) - (independent i - independent (i + 1)))) =
    (∑ i ∈ range n, (step (i + 1) - step i) * (disjoint i - independent i)) +
    ∑ i ∈ range n, step i * (disjoint i - overlap i) := by
  let boundary : ℕ → ℝ := fun i => step i * (overlap i - independent i)
  have ht (k : ℕ) :
      ∑ i ∈ range k, (boundary i - boundary (i + 1)) = boundary 0 - boundary k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; ring
  have hs : (∑ i ∈ range n, (boundary i - boundary (i + 1))) = 0 := by
    rw [ht]
    simp [boundary, hfirst, hlast]
  have hdecompose (i : ℕ) :
      step (i + 1) * (disjoint i - overlap (i + 1) - (independent i - independent (i + 1))) =
        (step (i + 1) - step i) * (disjoint i - independent i) +
          step i * (disjoint i - overlap i) + (boundary i - boundary (i + 1)) := by
    simp only [boundary]
    ring
  simp_rw [hdecompose, sum_add_distrib]
  rw [hs, add_zero]

/-- §24.3(4), restricted to one side of zero. Among weights in `[0,1]`
of a given total, moving weight to earlier slots can only reduce the rank moment. -/
theorem one_sided_rank_moment (n : ℕ) (mass : ℕ → ℝ)
    (hnon : ∀ i < n, 0 ≤ mass i) (hle : ∀ i < n, mass i ≤ 1) :
    (∑ i ∈ range n, mass i)^2 ≤ ∑ i ∈ range n, (2 * (i : ℝ) + 1) * mass i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := ih (fun i hi => hnon i (hi.trans (Nat.lt_succ_self _)))
      (fun i hi => hle i (hi.trans (Nat.lt_succ_self _)))
    have htotal : ∑ i ∈ range n, mass i ≤ (n : ℝ) := by
      calc
        _ ≤ ∑ _i ∈ range n, (1 : ℝ) :=
          sum_le_sum fun i hi => hle i ((mem_range.mp hi).trans (Nat.lt_succ_self _))
        _ = _ := by simp
    have hnon' := hnon n (Nat.lt_succ_self n)
    have hle' := hle n (Nat.lt_succ_self n)
    rw [sum_range_succ, sum_range_succ]
    nlinarith [mul_nonneg hnon' (sub_nonneg.mpr htotal),
      mul_nonneg hnon' (sub_nonneg.mpr hle')]

/-- The two sides of (24.3)(4), where `positive i = h_(i+1)` and
`negative i = 1-h_(-i)`. Zero masses may pad the shorter side. -/
theorem two_sided_rank_moment (n : ℕ) (positive negative : ℕ → ℝ)
    (hpositive : ∀ i < n, 0 ≤ positive i ∧ positive i ≤ 1)
    (hnegative : ∀ i < n, 0 ≤ negative i ∧ negative i ≤ 1) :
    ((∑ i ∈ range n, positive i) - ∑ i ∈ range n, negative i)^2 ≤
      ∑ i ∈ range n, (2 * (i : ℝ) + 1) * (positive i + negative i) := by
  have ha := one_sided_rank_moment n positive
    (fun i hi => (hpositive i hi).1) (fun i hi => (hpositive i hi).2)
  have hb := one_sided_rank_moment n negative
    (fun i hi => (hnegative i hi).1) (fun i hi => (hnegative i hi).2)
  have hap : 0 ≤ ∑ i ∈ range n, positive i :=
    sum_nonneg fun i hi => (hpositive i (mem_range.mp hi)).1
  have hbp : 0 ≤ ∑ i ∈ range n, negative i :=
    sum_nonneg fun i hi => (hnegative i (mem_range.mp hi)).1
  simp_rw [mul_add, sum_add_distrib]
  nlinarith [mul_nonneg hap hbp]

end WindowRanks

namespace WindowRanks

/-- The telescoping bound in §24.1 for the inside part. `absent i` is the
passing rate at rank `i` conditional on the label being absent. The inclusion
difference for the central chain is multiplied by a number in `[0,1]`. -/
theorem coefficient_one_sided (n : ℕ) (absent present weight : ℕ → ℝ)
    (hweight : ∀ i < n, weight i ∈ Set.Icc 0 1)
    (hnested : ∀ i < n, absent (i + 1) ≤ absent i)
    (hshift : ∀ i < n, present i ≤ absent i)
    (hfirst : absent 0 ≤ 1) (hlast : 0 ≤ absent n) :
    ∑ i ∈ range n, weight i * (present i - absent (i + 1)) ≤ 1 := by
  have htelescope (k : ℕ) :
      ∑ i ∈ range k, (absent i - absent (i + 1)) = absent 0 - absent k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; ring
  calc
    _ ≤ ∑ i ∈ range n, (absent i - absent (i + 1)) := by
      apply sum_le_sum
      intro i hi
      have h := mem_range.mp hi
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_right (hshift i h) _) (hweight i h).1).trans
        (mul_le_of_le_one_left (sub_nonneg.mpr (hnested i h)) (hweight i h).2)
    _ = absent 0 - absent n := htelescope n
    _ ≤ 1 := by linarith

end WindowRanks
