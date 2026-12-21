module

public import TreeSwitchZero.ParamSpan
public import TreeSwitchZero.CompareNumerator

@[expose] public section


/-! Regularity of a form-valued quotient by comparison over all orders.
Use the finite span of the coefficients of one numerator. Extend its
coordinate functionals to compare with the other numerators. -/
namespace TreeSwitchZero.Residue.Forms
open Finset MvPolynomial Primitive Primitive.Poly
noncomputable section
variable {J ι V : Type}

def projectCoeff (f : RatFun V →ₗ[ℝ] ℝ) (y : MvPolynomial ι (RatFun V)) :
    MvPolynomial ι ℝ :=
  rep (Primitive.Poly.lift f.toAddMonoidHom (rep.symm y))

lemma projectCoeff_apply (f : RatFun V →ₗ[ℝ] ℝ) (y : MvPolynomial ι (RatFun V))
    (k : ι →₀ ℕ) : (projectCoeff f y).coeff k = f (y.coeff k) := rfl

lemma projectCoeff_mul (f : RatFun V →ₗ[ℝ] ℝ) (y : MvPolynomial ι (RatFun V))
    (q : MvPolynomial ι ℝ) : projectCoeff f (extend q * y) = q * projectCoeff f y := by
  classical
  ext k
  rw [projectCoeff_apply, coeff_mul, map_sum, coeff_mul]
  apply sum_congr rfl
  intro ij _
  rw [extend, coeff_map, ← Algebra.smul_def, map_smul, smul_eq_mul, projectCoeff_apply]

theorem Supported.expand {M : Submodule ℝ (RatFun V)}
    {y : MvPolynomial ι (RatFun V)} (hy : Supported M y) :
    ∃ (n : ℕ) (u : Fin n → RatFun V) (f : Fin n → RatFun V →ₗ[ℝ] ℝ),
      (∀ i, u i ∈ M) ∧ y = ∑ i, C (u i) * extend (projectCoeff (f i) y) := by
  classical
  let S := y.coeff '' (↑y.support : Set (ι →₀ ℕ))
  let P := Submodule.span ℝ S
  have hP : P ≤ M := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, _, rfl⟩
    exact hy k
  have hyP (k) : y.coeff k ∈ P := by
    by_cases h : k ∈ y.support
    · exact Submodule.subset_span ⟨k, h, rfl⟩
    · rw [notMem_support_iff.mp h]
      exact P.zero_mem
  have : FiniteDimensional ℝ P :=
    FiniteDimensional.span_of_finite ℝ (y.support.finite_toSet.image _)
  let B := Module.finBasis ℝ P
  choose f hf using fun i => (B.coord i).exists_extend
  refine ⟨_, fun i => B i, f, fun i => hP (B i).property, ?_⟩
  ext k
  let z : P := ⟨_, hyP k⟩
  have h (i) : f i (y.coeff k) = B.repr z i :=
    DFunLike.congr_fun (hf i) z
  rw [coeff_sum]
  simp only [coeff_C_mul, extend, coeff_map, projectCoeff_apply, h]
  change P.subtype z = _
  conv_lhs => rw [← B.sum_repr z, map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul, Algebra.smul_def, mul_comm]
  rfl

variable [DecidableEq ι]

lemma regular_coordinates {n : ℕ} (pairs : List (ι × ι))
    (q : MvPolynomial ι ℝ) (a : Fin n → MvPolynomial ι ℝ) (hq : q ≠ 0)
    (orders : ∀ order : List (ι × ι), order.Perm pairs → ∀ i,
      ∃ (ps : List (MvPolynomial ι ℝ)) (b : MvPolynomial ι ℝ),
        ps.prod * a i = q * b ∧ ∀ p ∈ ps, Exchange.Possible order p) :
    ∃ (d : MvPolynomial ι ℝ) (b : Fin n → MvPolynomial ι ℝ), constantCoeff d ≠ 0 ∧ ∀ i, d * a i = q * b i := by
  let P := MvPolynomial ι ℝ
  let f := algebraMap P (FractionRing P)
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hn : f q ≠ 0 := fun h => hq (hf (h.trans (map_zero f).symm))
  have eq (i) (r s : P) : f r * (f (a i) / f q) = f s ↔ r * a i = q * s := by
    rw [← mul_div_assoc, div_eq_iff hn, mul_comm (f s), ← map_mul, ← map_mul,
      hf.eq_iff]
  have hall (order) (perm : List.Perm order pairs) (i) :
      ∃ ps : List P, Clears f (f (a i) / f q) ps.prod ∧ ∀ p ∈ ps, Exchange.Possible order p := by
    obtain ⟨ps,b,hb,hp⟩ := orders order perm i
    exact ⟨ps, ⟨b, (eq _ _ _).mpr hb⟩, hp⟩
  obtain ⟨d,hd,clears⟩ := Exchange.common_denominator f hf (fun i => f (a i) / f q) pairs hall
  rw [eval_zero'] at hd
  choose b hb using clears
  exact ⟨d,b,hd,fun i => (eq _ _ _).mp (hb i)⟩

theorem Supported.regular {M : Submodule ℝ (RatFun V)}
    {y : MvPolynomial ι (RatFun V)} (hy : Supported M y)
    (pairs : List (ι × ι)) {q : MvPolynomial ι ℝ} (hq : q ≠ 0)
    (orders : ∀ order : List (ι × ι), order.Perm pairs →
      ∃ (ps : List (MvPolynomial ι ℝ)) (z : MvPolynomial ι (RatFun V)),
        extend ps.prod * y = extend q * z ∧ ∀ p ∈ ps, Exchange.Possible order p) :
    ∃ (d : MvPolynomial ι ℝ) (z : MvPolynomial ι (RatFun V)), constantCoeff d ≠ 0 ∧
      Supported M z ∧ extend d * y = extend q * z := by
  obtain ⟨n,u,f,hu,he⟩ := hy.expand
  have h (order) (perm : List.Perm order pairs) (i) :
      ∃ (ps : List (MvPolynomial ι ℝ)) (b : MvPolynomial ι ℝ),
        ps.prod * projectCoeff (f i) y = q * b ∧ ∀ p ∈ ps, Exchange.Possible order p := by
    obtain ⟨ps,z,hz,hp⟩ := orders order perm
    refine ⟨ps,projectCoeff (f i) z,?_,hp⟩
    rw [← projectCoeff_mul, ← projectCoeff_mul, hz]
  obtain ⟨d,b,hd,hb⟩ := regular_coordinates pairs q (fun i => projectCoeff (f i) y) hq h
  refine ⟨d,∑ i, C (u i) * extend (b i),hd,?_,?_⟩
  · intro k
    rw [coeff_sum]
    apply M.sum_mem
    intro i _
    rw [mul_comm]
    exact (supported_C (hu i)).mul (b i) k
  · conv_lhs => rw [he]
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_left_comm, ← map_mul, hb, map_mul, mul_left_comm]

end
end TreeSwitchZero.Residue.Forms
