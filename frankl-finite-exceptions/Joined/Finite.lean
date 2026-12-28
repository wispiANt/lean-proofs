module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.SuccPred
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Joined.PairDefinitions

@[expose] public section

namespace Window.Pairs

open Finset

noncomputable section

example : (-1 : ℤ) ∉ cutoffSupport (-1) := by decide

example : (0 : ℤ) ∈ cutoffSupport (-1) := by decide

example : (1 : ℤ) ∈ cutoffSupport 1 := by decide

private theorem baseline_jump (z i : ℤ) :
    baseline (z - i) - baseline (z - i + 1) = if z = i then 1 else 0 := by
  unfold baseline
  split_ifs <;> first | omega | norm_num

private theorem sum_Ioc_difference (f : ℤ → ℝ) (a b : ℤ) (hab : a ≤ b) :
    ∑ i ∈ Ioc a b, (f i - f (i - 1)) = f b - f a := by
  induction b, hab using Int.leInduction with
  | base => simp
  | succ b hab ih =>
    have hs : Ioc a (b + 1) = insert (b + 1) (Ioc a b) := by
      ext i
      simp only [mem_Ioc, mem_insert]
      omega
    rw [hs, sum_insert (by simp)]
    rw [ih]
    simp

private theorem sum_cutoff_difference (T : ℤ) (f : ℤ → ℝ) :
    f T - f 0 = ∑ i ∈ cutoffSupport T, cutoffDifference T i * (f i - f (i - 1)) := by
  by_cases h : 0 ≤ T
  · rw [cutoffSupport, min_eq_right h, max_eq_left h]
    have hc (i : ℤ) (hi : i ∈ Ioc 0 T) : cutoffDifference T i = 1 := by
      obtain ⟨hi₀, hiT⟩ := mem_Ioc.mp hi
      simp [cutoffDifference, baseline, hiT, not_le.mpr hi₀]
    calc
      f T - f 0 = ∑ i ∈ Ioc 0 T, (f i - f (i - 1)) :=
        (sum_Ioc_difference f 0 T h).symm
      _ = _ := by
        apply sum_congr rfl
        intro i hi
        rw [hc i hi, one_mul]
  · have hT : T ≤ 0 := le_of_not_ge h
    rw [cutoffSupport, min_eq_left hT, max_eq_right hT]
    have hc (i : ℤ) (hi : i ∈ Ioc T 0) : cutoffDifference T i = -1 := by
      obtain ⟨hiT, hi₀⟩ := mem_Ioc.mp hi
      simp [cutoffDifference, baseline, not_le.mpr hiT, hi₀]
    calc
      f T - f 0 = -(f 0 - f T) := by ring
      _ = -(∑ i ∈ Ioc T 0, (f i - f (i - 1))) := by
        rw [sum_Ioc_difference f T 0 hT]
      _ = _ := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro i hi
        rw [hc i hi, neg_one_mul]

/-- §32.5, with the sum taken over the support of the signed cutoff difference.
The survival sequence can be arbitrary since the identity does not use monotonicity. -/
theorem telescope (T z : ℤ) (d : ℤ → ℤ → ℝ) (g : ℤ → Bool) :
    d z T * ((if g (z - T) then 1 else 0) - baseline z) =
      d z 0 * centeredSurvival g z +
        ∑ i ∈ cutoffSupport T, cutoffDifference T i * trialIncrement d g z i := by
  let f (i : ℤ) : ℝ := d z i * ((if g (z - i) then 1 else 0) - baseline z)
  change f T = d z 0 * centeredSurvival g z + _
  have hzero : d z 0 * centeredSurvival g z = f 0 := by simp [f, centeredSurvival]
  have hstep (i : ℤ) : trialIncrement d g z i = f i - f (i - 1) := by
    rw [trialIncrement, ← baseline_jump]
    simp only [centeredSurvival, f, show z - (i - 1) = z - i + 1 by omega]
    ring
  rw [hzero]
  simp_rw [hstep]
  rw [← sum_cutoff_difference]
  ring

/-- The two axis sums and the mixed difference in §32.6(5) telescope
to the difference of the primitive at the total cutoff and zero. -/
theorem split_primitive_telescope (T₁ T₂ : ℤ) (φ : ℤ → ℝ) :
    (∑ i ∈ cutoffSupport T₁, cutoffDifference T₁ i * (φ i - φ (i - 1))) +
    (∑ j ∈ cutoffSupport T₂, cutoffDifference T₂ j * (φ j - φ (j - 1))) +
    (∑ i ∈ cutoffSupport T₁, ∑ j ∈ cutoffSupport T₂,
      cutoffDifference T₁ i * cutoffDifference T₂ j *
        ((φ (i + j) - φ (i + j - 1)) - (φ (i + j - 1) - φ (i + j - 2)))) =
    φ (T₁ + T₂) - φ 0 := by
  rw [← sum_cutoff_difference, ← sum_cutoff_difference]
  have hrow (i : ℤ) :
      (∑ j ∈ cutoffSupport T₂, cutoffDifference T₁ i * cutoffDifference T₂ j *
        ((φ (i + j) - φ (i + j - 1)) - (φ (i + j - 1) - φ (i + j - 2)))) =
      cutoffDifference T₁ i *
        ((φ (i + T₂) - φ (i + T₂ - 1)) - (φ i - φ (i - 1))) := by
    have h := sum_cutoff_difference T₂ (fun j => φ (i + j) - φ (i + j - 1))
    simp only [add_zero] at h
    rw [h, mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [show i + (j - 1) = i + j - 1 by omega,
      show i + j - 1 - 1 = i + j - 2 by omega]
    ring
  simp_rw [hrow]
  have hcol :
      (∑ i ∈ cutoffSupport T₁, cutoffDifference T₁ i *
        ((φ (i + T₂) - φ (i + T₂ - 1)) - (φ i - φ (i - 1)))) =
      (φ (T₁ + T₂) - φ T₁) - (φ T₂ - φ 0) := by
    have h := sum_cutoff_difference T₁ (fun i => φ (i + T₂) - φ i)
    simp only [zero_add] at h
    rw [h]
    apply sum_congr rfl
    intro i hi
    rw [show i - 1 + T₂ = i + T₂ - 1 by omega]
    ring
  rw [hcol]
  ring

end
end Window.Pairs
