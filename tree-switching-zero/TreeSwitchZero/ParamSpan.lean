module

public import TreeSwitchZero.FormsSpecialize
public import TreeSwitchZero.Ordering

@[expose] public section


/-! Coefficientwise membership for forms polynomial in the parameters. -/
namespace TreeSwitchZero.Residue.Forms
open Finset MvPolynomial Primitive Primitive.Poly
noncomputable section
variable {J ι V : Type}

def Supported (M : Submodule ℝ (RatFun V)) (y : MvPolynomial ι (RatFun V)) : Prop :=
  ∀ k, y.coeff k ∈ M

variable {M : Submodule ℝ (RatFun V)} {y z : MvPolynomial ι (RatFun V)}

lemma Supported.add (hy : Supported M y) (hz : Supported M z) : Supported M (y + z) := by
  intro k
  exact M.add_mem (hy k) (hz k)

lemma Supported.sub (hy : Supported M y) (hz : Supported M z) : Supported M (y - z) := by
  intro k
  exact M.sub_mem (hy k) (hz k)

lemma supported_C {t : RatFun V} (ht : t ∈ M) :
    Supported M (C t : MvPolynomial ι _) := by
  classical
  intro k
  rw [coeff_C]
  split
  · exact ht
  · exact M.zero_mem

lemma Supported.mul (hy : Supported M y) (p : MvPolynomial ι ℝ) :
    Supported M (extend p * y) := by
  intro k
  classical
  rw [coeff_mul]
  apply M.sum_mem
  intro ij _
  rw [extend, coeff_map, ← Algebra.smul_def]
  exact M.smul_mem _ (hy _)

lemma extend_inj : Function.Injective (extend (ι := ι) (V := V)) := by
  exact MvPolynomial.map_injective _ (algebraMap ℝ (RatFun V)).injective

lemma extend_ne {q : MvPolynomial ι ℝ} (hq : q ≠ 0) :
    (extend q : MvPolynomial ι (RatFun V)) ≠ 0 :=
  fun h => hq (extend_inj (h.trans (map_zero extend).symm))

lemma supported_sum (hy : Supported M y) :
    ∃ s : Finset (ι →₀ ℕ), ∃ p : (ι →₀ ℕ) → MvPolynomial ι ℝ,
       (∀ i ∈ s, y.coeff i ∈ M) ∧ y = ∑ i ∈ s, extend (p i) * C (y.coeff i) := by
  refine ⟨y.support, fun i => monomial i 1, fun i _ => hy i, ?_⟩
  simp only [extend, map_monomial, map_one, C_apply, monomial_mul_monomial, add_zero, one_mul]
  exact (as_sum y)

end
end TreeSwitchZero.Residue.Forms
