module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Splitting the square at exponent p

Dividing u² by X^p - X fixes the integration constant in characteristic p.
The derivative identity then bounds the remainder.
-/

open Polynomial

namespace RangeGap

variable {p : ℕ} [hp : Fact p.Prime]

/-- Below p, a degree bound on the derivative gives one on the polynomial. -/
private lemma degree_below_char (B : (ZMod p)[X]) (n : ℕ) (hb : B.natDegree < p)
    (hd : (derivative B).natDegree ≤ n) : B.natDegree ≤ n + 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases h : B.natDegree < i
  · exact coeff_eq_zero_of_natDegree_lt h
  cases i with
  | zero => omega
  | succ j =>
    have hz := coeff_eq_zero_of_natDegree_lt (p := derivative B) (n := j) (by omega)
    rw [coeff_derivative, ← Nat.cast_add_one] at hz
    have hn : ((j + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    exact (mul_eq_zero.mp hz).resolve_right hn

/-- Differentiating the quotient-remainder decomposition determines A' and B'
separately, since the difference between the two candidate remainders has
degree less than p and is divisible by X^p - X. -/
lemma truncate_square (u R : (ZMod p)[X]) (t : ℕ)
    (heq : u * derivative u = (1 + R) * u + R * (X ^ p - X))
    (hdr : R.natDegree = 2 * t)
    (hdu : 2 * u.natDegree = p + 2 * t + 1)
    (hlt : u.natDegree + 2 * t + 1 < p) :
    ∃ A B : (ZMod p)[X], u ^ 2 = A * (X ^ p - X) + B ∧ derivative A = 2 * R ∧
      derivative B = 2 * (1 + R) * u + A ∧ A.natDegree = 2 * t + 1 ∧
      B.natDegree ≤ u.natDegree + 2 * t + 1 := by
  let W : (ZMod p)[X] := X ^ p - X
  let A := u ^ 2 /ₘ W
  let B := u ^ 2 %ₘ W
  have hw : W.natDegree = p := by
    unfold W
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X, natDegree_X_pow]
    exact hp.out.one_lt
  have hm : W.Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp.out.one_lt)
  have hA : A.natDegree = 2 * t + 1 := by
    unfold A
    rw [natDegree_divByMonic _ hm, hw, natDegree_pow]
    omega
  have hB : B.natDegree < p := by
    have hn : W ≠ 1 := by
      intro h
      rw [h, natDegree_one] at hw
      omega
    exact (natDegree_modByMonic_lt (u ^ 2) hm hn).trans_eq hw
  have hsplit : u ^ 2 = A * W + B := by
    rw [mul_comm A W, add_comm]
    exact (modByMonic_add_div (u ^ 2) W).symm
  have hlow : (2 * (1 + R) * u + A).natDegree ≤ u.natDegree + 2 * t := by
    have h₁ := natDegree_add_le (1 : (ZMod p)[X]) R
    rw [natDegree_one] at h₁
    have h₂ := natDegree_mul_le (p := 2) (q := 1 + R)
    rw [natDegree_ofNat] at h₂
    have h₃ := natDegree_mul_le (p := 2 * (1 + R)) (q := u)
    exact (natDegree_add_le _ _).trans (by omega)
  have hdW : derivative W = -1 := by
    unfold W
    rw [derivative_sub, derivative_X_pow, ZMod.natCast_self, C_0, zero_mul, derivative_X, zero_sub]
  have hd : (derivative A - 2 * R) * W =
      2 * (1 + R) * u + A - derivative B := by
    have h := congrArg (derivative (R := ZMod p)) hsplit
    rw [pow_two, derivative_mul, derivative_add, derivative_mul, hdW] at h
    change u * derivative u = (1 + R) * u + R * W at heq
    linear_combination 2 * heq - h
  have hdA : derivative A = 2 * R := by
    by_contra hn
    have hne : W ≠ 0 := ne_zero_of_natDegree_gt (hw.symm ▸ hp.out.pos : 0 < W.natDegree)
    have hbound := natDegree_sub_le (2 * (1 + R) * u + A) (derivative B)
    rw [← hd, natDegree_mul (sub_ne_zero.mpr hn) hne, hw] at hbound
    have := natDegree_derivative_le B
    omega
  have hdB : derivative B = 2 * (1 + R) * u + A := by
    rw [hdA, sub_self, zero_mul] at hd
    exact (sub_eq_zero.mp hd.symm).symm
  exact ⟨A, B, hsplit, hdA, hdB, hA, degree_below_char B _ hB (by rw [hdB]; exact hlow)⟩

end RangeGap
