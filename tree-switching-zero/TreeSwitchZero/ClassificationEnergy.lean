module

public import TreeSwitchZero.Classification
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section


/-! Integrality of the second moment, via the top coefficients of X² f.
The factor X² makes the same formula valid in degrees zero and one. -/
namespace TreeSwitchZero.Classification
open Polynomial Finset
open scoped Classical

private noncomputable def padded (s : Finset ℝ) : ℝ[X] := X^2 * ∏ x ∈ s, (X - C x)

private theorem padded_coeff (s : Finset ℝ) :
    (padded s).coeff (s.card + 2) = 1 ∧
      ∑ x ∈ s, x^2 = ((padded s).coeff (s.card + 1))^2 - 2 * (padded s).coeff s.card := by
  induction s using Finset.induction_on with
  | empty => norm_num [padded, coeff_X_pow]
  | @insert x s hx ih =>
    have h : padded (insert x s) = X * padded s - C x * padded s := by
      unfold padded
      rw [prod_insert hx]
      ring
    have hz : (padded s).coeff (s.card + 1 + 2) = 0 := by
      have hd : (padded s).natDegree = s.card + 2 := by
        rw [padded, mul_comm, natDegree_mul_X_pow]
        · simp
        · exact prod_ne_zero_iff.mpr fun y _ => (monic_X_sub_C y).ne_zero
      apply coeff_eq_zero_of_natDegree_lt
      omega
    rw [h, sum_insert hx, card_insert_of_notMem hx, ih.2]
    simp only [coeff_sub, coeff_X_mul, coeff_C_mul, hz, ih.1]
    constructor <;> ring

variable {f : ℚ[X]} (h : RealBlock f)
include h

theorem RealBlock.int_poly : ∃ p : ℤ[X], f.map (algebraMap ℚ ℝ) = p.map (algebraMap ℤ ℝ) := by
  obtain ⟨⟨x,hx,rfl⟩,_⟩ := h
  exact ⟨minpoly ℤ x, by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx, Polynomial.map_map,
      IsScalarTower.algebraMap_eq ℤ ℚ ℝ]⟩

theorem RealBlock.factor :
    f.map (algebraMap ℚ ℝ) = ∏ x ∈ conjugates f, (X - C x) := by
  have nd : (f.map (algebraMap ℚ ℝ)).roots.Nodup := nodup_roots h.irreducible.separable.map
  rw [h.2.eq_prod_roots_of_monic (h.monic.map _)]
  simp only [conjugates, Finset.prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr nd]

theorem RealBlock.energy_int : ∃ k : ℤ, energy f = k := by
  obtain ⟨p,hp⟩ := h.int_poly
  let q := X^2 * p
  let d := (conjugates f).card
  have eq : padded (conjugates f) = q.map (algebraMap ℤ ℝ) := by
    rw [padded, ← h.factor, hp]
    simp [q]
  refine ⟨(q.coeff (d + 1))^2 - 2 * q.coeff d, ?_⟩
  rw [energy, (padded_coeff (conjugates f)).2, eq]
  simp [coeff_map, d]

theorem RealBlock.norm_bound (a : ℤ) (ha : (a : ℝ) ∉ conjugates f) :
    1 ≤ ∏ x ∈ conjugates f, |(a : ℝ) - x| := by
  obtain ⟨p,hp⟩ := h.int_poly
  have eq : ∏ x ∈ conjugates f, ((a : ℝ) - x) = ((p.eval a : ℤ) : ℝ) := by
    have e := congrArg (Polynomial.eval (a : ℝ)) (h.factor.symm.trans hp)
    simpa [eval_prod, eval_map_apply] using e
  rw [← abs_prod, eq]
  have hn : p.eval a ≠ 0 := by
    have hm : ∏ x ∈ conjugates f, ((a : ℝ) - x) ≠ 0 :=
      prod_ne_zero_iff.mpr fun x hx => sub_ne_zero.mpr (fun he => ha (he ▸ hx))
    rw [eq] at hm
    exact_mod_cast hm
  exact_mod_cast Int.one_le_abs hn

end TreeSwitchZero.Classification
