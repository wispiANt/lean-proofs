/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/
/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PDEAtlas Team
-/
-- Adapted for Lean 4.36. Imports narrowed, PDE namespace removed, and excerpts joined.
module
public import Krivine.DiskNum
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.Ring.Abs

@[expose] public section
noncomputable section
open Polynomial Finset
namespace CAS.Numerics
/-- An integer polynomial whose coefficients are all smaller than `b > 0` in absolute value, and
that vanishes at `b`, is zero. -/
theorem intPolynomial_eq_zero_of_eval_eq_zero {b : ℤ} (hb : 0 < b) (p : ℤ[X])
    (hbound : ∀ k, |p.coeff k| < b) (heval : p.eval b = 0) : p = 0 := by
  have constant_zero (q : ℤ[X]) (hsmall : |q.coeff 0| < b) (hzero : q.eval b = 0) :
      q.coeff 0 = 0 := by
    have hsplit := congrArg (Polynomial.eval b) q.X_mul_divX_add
    simp only [eval_add, eval_mul, eval_X, eval_C, hzero] at hsplit
    have hdvd : b ∣ q.coeff 0 := ⟨-q.divX.eval b, by linarith⟩
    exact Int.eq_zero_of_abs_lt_dvd hdvd hsmall
  have coeff_zero (k : ℕ) : ∀ q : ℤ[X],
      (∀ j, |q.coeff j| < b) → q.eval b = 0 → q.coeff k = 0 := by
    induction k with
    | zero => exact fun q hsmall hzero ↦ constant_zero q (hsmall 0) hzero
    | succ k ih =>
      intro q hsmall hzero
      have hc := constant_zero q (hsmall 0) hzero
      have hsplit := congrArg (Polynomial.eval b) q.X_mul_divX_add
      simp only [eval_add, eval_mul, eval_X, eval_C, hzero, hc, add_zero] at hsplit
      have hd : q.divX.eval b = 0 := (mul_eq_zero.mp hsplit).resolve_left hb.ne'
      simpa only [coeff_divX] using
        ih q.divX (fun j ↦ by simpa only [coeff_divX] using hsmall (j + 1)) hd
  ext k
  simpa only [Polynomial.coeff_zero] using coeff_zero k p hbound heval

/-- Integer polynomials whose coefficients differ by less than `b > 0` in absolute value are
equal when they take the same value at `b`. -/
theorem intPolynomial_eq_of_eval_eq {b : ℤ} (hb : 0 < b) (p q : ℤ[X])
    (hbound : ∀ k, |p.coeff k - q.coeff k| < b) (heval : p.eval b = q.eval b) :
    p = q := by
  refine sub_eq_zero.mp (intPolynomial_eq_zero_of_eval_eq_zero hb _ (by simpa only [coeff_sub]) ?_)
  simpa only [eval_sub, sub_eq_zero] using heval
/-- Kronecker substitution: the outer variable of a polynomial in two variables becomes
`X ^ S`, the inner one `X`. -/
def kroneckerSubstitution (S : ℕ) : Polynomial (Polynomial ℤ) →+* Polynomial ℤ :=
  Polynomial.evalRingHom (X ^ S)

/-- Every coefficient in the outer variable has degree at most `d` in the inner one. -/
def InnerDegreeLE (d : ℕ) (F : Polynomial (Polynomial ℤ)) : Prop :=
  ∀ k, (F.coeff k).natDegree ≤ d

/-- If the coefficients of `F` and of `G` in the outer variable have degree at most `d` in the
inner one, then so do those of `F + G`. -/
theorem InnerDegreeLE.add {d : ℕ} {F G : Polynomial (Polynomial ℤ)} (hF : InnerDegreeLE d F)
    (hG : InnerDegreeLE d G) : InnerDegreeLE d (F + G) := fun k ↦ by
  rw [coeff_add]
  exact (natDegree_add_le _ _).trans (max_le (hF k) (hG k))

/-- If the coefficients of `F` in the outer variable have degree at most `d` in the inner one,
then so do those of `-F`. -/
theorem InnerDegreeLE.neg {d : ℕ} {F : Polynomial (Polynomial ℤ)} (hF : InnerDegreeLE d F) :
    InnerDegreeLE d (-F) := fun k ↦ by
  rw [coeff_neg, natDegree_neg]
  exact hF k

/-- If the coefficients of `F` and of `G` in the outer variable have degree at most `d` in the
inner one, then so do those of `F - G`. -/
theorem InnerDegreeLE.sub {d : ℕ} {F G : Polynomial (Polynomial ℤ)} (hF : InnerDegreeLE d F)
    (hG : InnerDegreeLE d G) : InnerDegreeLE d (F - G) := by
  rw [sub_eq_add_neg]
  exact hF.add hG.neg

/-- If the coefficients of `F` in the outer variable have degree at most `d` in the inner one and
those of `G` at most `e`, then those of `F * G` have degree at most `d + e` in the inner one. -/
theorem InnerDegreeLE.mul {d e : ℕ} {F G : Polynomial (Polynomial ℤ)}
    (hF : InnerDegreeLE d F) (hG : InnerDegreeLE e G) : InnerDegreeLE (d + e) (F * G) :=
  fun k ↦ by
    rw [coeff_mul]
    exact natDegree_sum_le_of_forall_le _ _ fun x _ ↦
      (natDegree_mul_le).trans (add_le_add (hF x.1) (hG x.2))

/-- If the coefficients of `F` in the outer variable have degree at most `d` in the inner one and
`d ≤ e`, then they have degree at most `e` in the inner one. -/
theorem InnerDegreeLE.mono {d e : ℕ} {F : Polynomial (Polynomial ℤ)} (hF : InnerDegreeLE d F)
    (hde : d ≤ e) : InnerDegreeLE e F := fun k ↦ (hF k).trans hde

/-- The coefficients of a Kronecker substitution are the coefficients of the two-variable
polynomial when the inner degrees stay below the stride. -/
theorem coeff_kroneckerSubstitution {S d : ℕ} {F : Polynomial (Polynomial ℤ)}
    (hF : InnerDegreeLE d F) (hdS : d < S) (k : ℕ) {l : ℕ} (hl : l < S) :
    (kroneckerSubstitution S F).coeff (S * k + l) = (F.coeff k).coeff l := by
  rw [kroneckerSubstitution, coe_evalRingHom, eval_eq_sum, Polynomial.sum, finsetSum_coeff]
  simp only [← pow_mul, coeff_mul_X_pow']
  rw [sum_eq_single k]
  · rw [ite_eq_left (by nlinarith), show S * k + l - S * k = l by omega]
  · intro n _ hn
    split_ifs with h
    · rcases lt_or_gt_of_ne hn with hlt | hgt
      · refine coeff_eq_zero_of_natDegree_lt ((hF n).trans_lt ?_)
        have : S * n + S ≤ S * k := by nlinarith
        omega
      · have : S * k + S ≤ S * n := by nlinarith
        omega
    · rfl
  · intro hk
    rw [notMem_support_iff.mp hk, coeff_zero]
    simp

/-- Past the degrees, the Kronecker substitution vanishes. -/
theorem coeff_kroneckerSubstitution_eq_zero {S d D : ℕ} {F : Polynomial (Polynomial ℤ)}
    (hF : InnerDegreeLE d F) (hD : ∀ k, D < k → F.coeff k = 0) (hdS : d < S) {n : ℕ}
    (hn : S * D + d < n) : (kroneckerSubstitution S F).coeff n = 0 := by
  have hS : 0 < S := by omega
  rw [← Nat.div_add_mod n S, coeff_kroneckerSubstitution hF hdS _ (Nat.mod_lt _ hS)]
  by_cases hk : D < n / S
  · rw [hD _ hk, coeff_zero]
  · refine coeff_eq_zero_of_natDegree_lt ((hF _).trans_lt ?_)
    have h₁ : S * (n / S) ≤ S * D := Nat.mul_le_mul_left _ (by omega)
    have h₂ := Nat.div_add_mod n S
    omega

/-- Kronecker substitution is injective on polynomials with inner degrees below the stride. -/
theorem kroneckerSubstitution_injective {S d : ℕ} {F G : Polynomial (Polynomial ℤ)}
    (hF : InnerDegreeLE d F) (hG : InnerDegreeLE d G) (hdS : d < S)
    (h : kroneckerSubstitution S F = kroneckerSubstitution S G) : F = G := by
  ext k l
  by_cases hl : l < S
  · rw [← coeff_kroneckerSubstitution hF hdS k hl, ← coeff_kroneckerSubstitution hG hdS k hl, h]
  · rw [coeff_eq_zero_of_natDegree_lt ((hF k).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt ((hG k).trans_lt (by omega))]


theorem decode {F G : Polynomial (Polynomial ℤ)}
    (hF : InnerDegreeLE 19 F) (hG : InnerDegreeLE 19 G)
    (hbound : ∀ k, |(kroneckerSubstitution 20 F).coeff k -
      (kroneckerSubstitution 20 G).coeff k| < (2:ℤ)^192)
    (heval : (kroneckerSubstitution 20 F).eval (2^192) =
             (kroneckerSubstitution 20 G).eval (2^192)) : F = G :=
  kroneckerSubstitution_injective hF hG (by decide : 19 < 20)
    (intPolynomial_eq_of_eval_eq (by decide : (0:ℤ) < 2^192) _ _ hbound heval)

end CAS.Numerics
