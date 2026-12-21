module

public import TreeSwitchZero.Reduction
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section


/-! Passage from Wu and Yang Theorem 1.1, in permanent form, to the
square-zero labels used in the two-copy reduction. -/
namespace TreeSwitchZero
open Finset MvPolynomial
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

omit [Fintype I] [DecidableEq I] in
theorem square_zero_coeff {m : I →₀ ℕ} (hm : ∀ j, m j ≤ 1)
    {p : MvPolynomial I ℝ}
    (hp : p ∈ Ideal.span (Set.range fun i : I => (X i : MvPolynomial I ℝ)^2)) :
    ∀ q : MvPolynomial I ℝ, (q * p).coeff m = 0 := by
    induction hp using Submodule.span_induction with
    | mem p h =>
      obtain ⟨i, rfl⟩ := h
      intro q
      change (q * X i ^ 2).coeff m = 0
      rw [X_pow_eq_monomial, coeff_mul_monomial', ite_eq_right]
      intro h
      have hi := h i
      simp at hi
      have := hm i
      omega
    | zero => simp
    | add x y _ _ hx hy => intro q; rw [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy, zero_add]
    | smul a x _ h => intro q; rw [smul_eq_mul, ← mul_assoc, h]

private theorem labels (I : Type) [Fintype I] [DecidableEq I] :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℝ R) (x : I → R),
      (∀ i, x i ^ 2 = 0) ∧ ∏ i, x i ≠ 0 := by
  let J := Ideal.span (Set.range fun i : I => (X i : MvPolynomial I ℝ)^2)
  let m := Finsupp.indicator (univ : Finset I) fun _ _ => (1 : ℕ)
  refine ⟨MvPolynomial I ℝ ⧸ J, inferInstance, inferInstance, fun i => Ideal.Quotient.mk J (X i), fun i => ?_, ?_⟩
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨i, rfl⟩
  · rw [← map_prod]
    intro h
    have bad := square_zero_coeff (m := m) (by simp [m]) (Ideal.Quotient.eq_zero_iff_mem.mp h) 1
    rw [one_mul] at bad
    have good : (∏ i : I, (X i : MvPolynomial I ℝ)).coeff m = 1 := by
      simpa [m] using (coeff_prod_X_pow (R := ℝ) m (fun _ => 1) univ)
    exact one_ne_zero (good.symm.trans bad)

private theorem square_product {R : Type} [CommRing R] [Algebra ℝ R]
    (A : Matrix I I ℝ) (x : I → R) (hx : ∀ i, x i ^ 2 = 0) :
    ∏ i, form A x i = algebraMap ℝ R A.permanent * ∏ i, x i := by
  classical
  unfold form Matrix.permanent
  rw [Fintype.prod_sum, map_sum, sum_mul]
  symm
  refine Fintype.sum_of_injective (fun σ : Equiv.Perm I => ⇑σ.symm) ?_ _ _ ?_ ?_
  · intro σ τ h
    have e : σ.symm = τ.symm := Equiv.ext fun i => congrFun h i
    simpa using congrArg Equiv.symm e
  · intro f hf
    have hn : ¬Function.Injective f := by
      intro inj
      let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
      exact hf ⟨e.symm, rfl⟩
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨i,j,hij,ne⟩ := hn
    rw [prod_mul_distrib, ← mul_prod_erase _ (fun k => x (f k)) (mem_univ i),
      ← mul_prod_erase _ (fun k => x (f k)) (mem_erase.mpr ⟨Ne.symm ne, mem_univ j⟩),
      ← mul_assoc (x (f i)), hij, ← sq, hx, zero_mul, mul_zero]
  · intro σ
    rw [← Equiv.prod_comp σ (fun j => algebraMap ℝ R (A j (σ.symm j)) * x (σ.symm j))]
    simp only [Equiv.symm_apply_apply, map_prod, prod_mul_distrib]

def StrongMinor : Prop :=
  ∀ {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] (A : Matrix I V ℝ),
    (∀ s : Finset I, 2 * s.card ≤ (cols A s).card) →
    ∃ e : I ↪ V, (A.submatrix id e).permanent ≠ 0

theorem product_of_minor (h : StrongMinor) : StrongProduct := by
  classical
  intro I V _ _ A ha
  obtain ⟨e, he⟩ := h A ha
  obtain ⟨R, cr, alg, x, hx, hp⟩ := labels I
  let y := Function.extend e x (fun _ => 0)
  have away (j : V) (hj : j ∉ Set.range e) : y j = 0 :=
    Function.extend_apply' _ _ _ hj
  refine ⟨R, cr, alg, y, ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      rw [show y (e i) = x i from e.injective.extend_apply _ _ i, hx]
    · rw [away _ hj, sq, zero_mul]
  · have eq (i : I) : form A y i = form (A.submatrix id e) x i := by
      symm
      apply Fintype.sum_of_injective e e.injective
      · intro j hj; rw [away j hj, mul_zero]
      · intro j; rw [show y (e j) = x j from e.injective.extend_apply _ _ j]; rfl
    simp only [eq, square_product _ x hx, ← Algebra.smul_def]
    exact fun hz => hp ((smul_eq_zero.mp hz).resolve_left he)

theorem saxton_of_two_k (h : StrongMinor) : PaperLib.Matrix.SaxtonPermanentConjecture :=
  saxton_of_strong (product_of_minor h)

end TreeSwitchZero
