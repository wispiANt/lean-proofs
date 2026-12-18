module
public import Krivine.CertExpr

@[expose] public section

namespace Krivine.Cert.Expr
open Polynomial CAS.Numerics
noncomputable section

theorem val_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : R) (e : Expr) :
    f (val x y e) = val (f x) (f y) e := by
  induction e <;> simp [val, *]

theorem unpack {R : Type*} [CommRing R] (x y : R) (e : Expr) :
    eval₂RingHom (eval₂RingHom (Int.castRingHom R) x) y e.poly = val x y e := by
  rw [poly, val_map]
  simp

theorem collapse (e : Expr) :
    kroneckerSubstitution 20 e.poly = val (X : Polynomial ℤ) (X^20) e := by
  rw [poly, val_map]
  simp [kroneckerSubstitution]

theorem pack (e : Expr) (b : ℤ) :
    (kroneckerSubstitution 20 e.poly).eval b = packed e b := by
  rw [collapse, ← coe_evalRingHom, val_map]
  simp [packed]

theorem degree (e : Expr) : InnerDegreeLE e.deg e.poly := by
  induction e with
  | lit n =>
    intro k
    rw [poly, val, ← map_natCast (C : Polynomial ℤ →+* Poly), coeff_C]
    split <;> simp [deg]
  | u =>
    intro k
    rw [poly, val, coeff_C]
    split <;> simp [deg]
  | v =>
    intro k
    rw [poly, val, coeff_X]
    split <;> simp [deg]
  | plus a b ha hb =>
    exact (ha.mono (le_max_left _ b.deg)).add (hb.mono (le_max_right a.deg _))
  | times a b ha hb => exact ha.mul hb
  | neg a ha => exact ha.neg

theorem eval_envelope (e : Expr) : e.envelope.eval 1 = e.mass := by
  induction e <;> simp [envelope, mass, *]

theorem coeff_envelope (e : Expr) (k : ℕ) :
    |(val (X : Polynomial ℤ) (X^20) e).coeff k| ≤ e.envelope.coeff k := by
  induction e generalizing k with
  | lit n =>
    rw [val, envelope, ← map_natCast (C : ℤ →+* Polynomial ℤ), coeff_C]
    split <;> simp
  | u => rw [val, envelope, coeff_X]; split <;> simp
  | v => rw [val, envelope, coeff_X_pow]; split <;> simp
  | plus a b ha hb =>
    rw [val, envelope, coeff_add, coeff_add]
    exact (abs_add_le _ _).trans (add_le_add (ha k) (hb k))
  | times a b ha hb =>
    rw [val, envelope, coeff_mul, coeff_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ij _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (ha _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (ha _))
  | neg a ha => rw [val, envelope, coeff_neg, abs_neg]; exact ha k

theorem coeff_mass (e : Expr) (k : ℕ) :
    |(kroneckerSubstitution 20 e.poly).coeff k| ≤ e.mass := by
  rw [collapse]
  refine (coeff_envelope _ _).trans ?_
  by_cases h : e.envelope.coeff k = 0
  · rw [h]; exact Int.natCast_nonneg _
  rw [← eval_envelope, eval_eq_sum, Polynomial.sum]
  simp only [one_pow, mul_one]
  exact Finset.single_le_sum (fun j _ => (abs_nonneg _).trans (e.coeff_envelope j))
    (mem_support_iff.mpr h)

theorem sound {e q : Expr} (h : valid e q) : e.poly = q.poly := by
  obtain ⟨he,hq,hm,hp⟩ := h
  apply kroneckerSubstitution_injective (e.degree.mono he) (q.degree.mono hq) (by decide : 19 < 20)
  apply intPolynomial_eq_of_eval_eq (by decide : (0 : ℤ) < 2^224)
  · intro k
    exact lt_of_le_of_lt ((abs_sub _ _).trans (add_le_add (coeff_mass _ _) (coeff_mass _ _)))
      (by exact_mod_cast hm)
  · simpa only [pack] using hp

theorem valid_eval {e q : Expr} (h : valid e q) {R : Type*} [CommRing R] (x y : R) :
    val x y e = val x y q := by
  rw [← unpack, ← unpack x y q, sound h]

end
end Krivine.Cert.Expr
