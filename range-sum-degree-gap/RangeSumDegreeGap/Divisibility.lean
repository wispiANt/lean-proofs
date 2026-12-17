module

public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open Polynomial

namespace RangeGap

variable {p : ℕ} [Fact p.Prime]

/-- Differentiate the logarithmic derivative identity, keeping all factors.
This controls repeated roots of `u` without any squarefreeness hypothesis. -/
lemma detector_dvd (F u R A D : (ZMod p)[X])
    (heq : u * derivative F = R * F)
    (hder : derivative u = derivative F + 1)
    (hd : D = A * derivative u - R * u) :
    u ∣ R * (D - A) * (D - A * R) := by
  have hdiff := congrArg (derivative (R := ZMod p)) heq
  rw [derivative_mul, derivative_mul] at hdiff
  have hprod : R * derivative F * (derivative u - R) =
      u * (derivative R * derivative F - R * derivative (derivative F)) := by
    linear_combination R * hdiff - derivative R * heq
  refine ⟨A ^ 2 * (derivative R * derivative F - R * derivative (derivative F)) -
    R ^ 2 * (A * (derivative u - R) + (D - A)), ?_⟩
  rw [hd, hder]
  rw [hder] at hprod
  linear_combination A ^ 2 * hprod

/-- The detector product gives an upper bound even when `u` has roots outside
the prime field. -/
lemma gap_bound (F u R A D : (ZMod p)[X]) (t : ℕ)
    (hr : R ≠ 0)
    (heq : u * derivative F = R * F)
    (hder : derivative u = derivative F + 1)
    (hd : D = A * derivative u - R * u)
    (hn1 : D ≠ A) (hn2 : D ≠ A * R)
    (hdr : R.natDegree = 2 * t) (hda : A.natDegree = 2 * t + 1)
    (hdd : D.natDegree ≤ 4 * t + 1) : u.natDegree ≤ 10 * t + 2 := by
  have hne : R * (D - A) * (D - A * R) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hr (sub_ne_zero.mpr hn1)) (sub_ne_zero.mpr hn2)
  have h₁ := natDegree_sub_le D A
  have h₂ := natDegree_sub_le D (A * R)
  have h₃ := natDegree_mul_le (p := A) (q := R)
  have h₄ := natDegree_mul_le (p := R) (q := D - A)
  have h₅ := natDegree_mul_le (p := R * (D - A)) (q := D - A * R)
  have h₆ := natDegree_le_of_dvd (detector_dvd F u R A D heq hder hd) hne
  omega

end RangeGap
