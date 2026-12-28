module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowRanks

/-- The two weighted Hölder inequalities in the first-difference
term of the discrete merger moment comparison. -/
theorem merger_weighted_survival_holder {ι : Type*} (S : Finset ι)
    (W A : ι → ℝ) (p q : ℝ) (hpq : p.HolderConjugate q)
    (hW : ∀ i ∈ S, 0 < W i) (hA : ∀ i ∈ S, 0 ≤ A i) :
    (∑ i ∈ S, W i * (A i)^(1/q)) ≤
      (∑ i ∈ S, W i*A i)^(1/q) * (∑ i ∈ S, W i)^(1/p) ∧
    (∑ i ∈ S, (A i)^(1/p)) ≤
      (∑ i ∈ S, W i*A i)^(1/p) * (∑ i ∈ S, (W i)^(-(q/p)))^(1/q) := by
  have hInv : 1/q + 1/p = 1 := by
    simpa only [one_div] using hpq.symm.inv_add_inv_eq_one
  have hp : p ≠ 0 := hpq.pos.ne'
  have hq : q ≠ 0 := hpq.symm.pos.ne'
  constructor
  · let f i := (W i*A i)^(1/q)
    let g i := (W i)^(1/p)
    have H := Real.inner_le_Lp_mul_Lq_of_nonneg S (f := f) (g := g) hpq.symm
      (fun i hi => Real.rpow_nonneg (mul_nonneg (hW i hi).le (hA i hi)) _)
      (fun i hi => Real.rpow_nonneg (hW i hi).le _)
    have hF (i : ι) (hi : i ∈ S) : (f i)^q = W i*A i := by
      dsimp [f]
      rw [← Real.rpow_mul (mul_nonneg (hW i hi).le (hA i hi)),
        one_div_mul_cancel hq, Real.rpow_one]
    have hG (i : ι) (hi : i ∈ S) : (g i)^p = W i := by
      dsimp [g]
      rw [← Real.rpow_mul (hW i hi).le, one_div_mul_cancel hp, Real.rpow_one]
    have hFG (i : ι) (hi : i ∈ S) : f i * g i = W i * (A i)^(1/q) := by
      dsimp [f,g]
      rw [Real.mul_rpow (hW i hi).le (hA i hi), mul_right_comm,
        ← Real.rpow_add (hW i hi), hInv, Real.rpow_one]
    rwa [sum_congr rfl hF,sum_congr rfl hG,sum_congr rfl hFG] at H
  · let f i := (W i*A i)^(1/p)
    let g i := (W i)^(-(1/p))
    have H := Real.inner_le_Lp_mul_Lq_of_nonneg S (f := f) (g := g) hpq
      (fun i hi => Real.rpow_nonneg (mul_nonneg (hW i hi).le (hA i hi)) _)
      (fun i hi => Real.rpow_nonneg (hW i hi).le _)
    have hF (i : ι) (hi : i ∈ S) : (f i)^p = W i*A i := by
      dsimp [f]
      rw [← Real.rpow_mul (mul_nonneg (hW i hi).le (hA i hi)),
        one_div_mul_cancel hp, Real.rpow_one]
    have hG (i : ι) (hi : i ∈ S) : (g i)^q = (W i)^(-(q/p)) := by
      dsimp [g]
      rw [← Real.rpow_mul (hW i hi).le]
      congr 1
      ring
    have hFG (i : ι) (hi : i ∈ S) : f i * g i = (A i)^(1/p) := by
      dsimp [f,g]
      rw [Real.mul_rpow (hW i hi).le (hA i hi), mul_right_comm,
        ← Real.rpow_add (hW i hi), add_neg_cancel, Real.rpow_zero, one_mul]
    rwa [sum_congr rfl hF,sum_congr rfl hG,sum_congr rfl hFG] at H

end WindowRanks
