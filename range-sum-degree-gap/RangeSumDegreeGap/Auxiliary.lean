module

public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open Polynomial

namespace RangeGap

variable {p : ℕ} [Fact p.Prime]

/-- The auxiliary polynomial has controlled degree and differs from both
comparison polynomials. The proof avoids division by leading coefficients. -/
lemma auxiliary (u R A B : (ZMod p)[X]) (t : ℕ) (ht : 0 < t) (hu : u ≠ 0)
    (heq : u * derivative u = (1 + R) * u + R * (X ^ p - X))
    (hsq : u ^ 2 = A * (X ^ p - X) + B)
    (ha : derivative A = 2 * R) (hb : derivative B = 2 * (1 + R) * u + A)
    (hdr : R.natDegree = 2 * t) (hda : A.natDegree = 2 * t + 1)
    (hdb : B.natDegree ≤ u.natDegree + 2 * t + 1) (hp : 2 < p) :
    ∃ D, D = A * derivative u - R * u ∧ D ≠ A ∧ D ≠ A * R ∧ D.natDegree ≤ 4 * t + 1 := by
  let D := A * derivative u - R * u
  have hR : R ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdr
    omega
  have hD : u * (D - A) = R * (A * u - B) := by
    dsimp [D]
    linear_combination A * heq - R * hsq
  refine ⟨D, rfl, ?_, ?_, ?_⟩
  · -- If D = A, differentiating A * u = B forces R to be constant.
    intro h
    have hAu : A * u = B := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show R * (A * u - B) = 0 by
        rw [← hD, h, sub_self, mul_zero])).resolve_left hR
    have hdiff := congrArg derivative hAu
    rw [derivative_mul, ha, hb] at hdiff
    change A * derivative u - R * u = A at h
    have hr : R = 2 := by
      apply mul_right_cancel₀ hu
      linear_combination hdiff - h
    rw [hr, natDegree_ofNat] at hdr
    omega
  · -- If D = A * R, differentiating A * u = R * B gives a degree contradiction.
    intro h
    have hAu : A * u = R * B := by
      rw [h] at hD
      linear_combination -hD
    have hdiff := congrArg derivative hAu
    rw [derivative_mul, derivative_mul, ha, hb] at hdiff
    change A * derivative u - R * u = A * R at h
    have hpoly : 2 * R ^ 3 = R ^ 2 - A * derivative R := by
      apply mul_right_cancel₀ hu
      linear_combination R * (h - hdiff) + derivative R * hAu
    have htwo : (2 : ZMod p) ≠ 0 := by
      simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp)
    have htwo' : (2 : (ZMod p)[X]) ≠ 0 := by
      simpa only [map_ofNat] using (Polynomial.C_ne_zero.mpr htwo)
    have hdeg := congrArg natDegree hpoly
    rw [natDegree_mul htwo' (pow_ne_zero _ hR), natDegree_ofNat, natDegree_pow] at hdeg
    have hsub := natDegree_sub_le (R ^ 2) (A * derivative R)
    rw [natDegree_pow] at hsub
    have hmul := natDegree_mul_le (p := A) (q := derivative R)
    have hder := natDegree_derivative_le R
    omega
  · -- Bound the degree after multiplying by u, then subtract its degree.
    by_cases h : D = 0
    · simp [h]
    have hprod : u * D = A * u + R * (A * u - B) := by
      linear_combination hD
    have hd := natDegree_mul hu h
    rw [hprod] at hd
    have hau := natDegree_mul_le (p := A) (q := u)
    have hsub := natDegree_sub_le (A * u) B
    have hmul := natDegree_mul_le (p := R) (q := A * u - B)
    have hadd := natDegree_add_le (A * u) (R * (A * u - B))
    omega

end RangeGap
