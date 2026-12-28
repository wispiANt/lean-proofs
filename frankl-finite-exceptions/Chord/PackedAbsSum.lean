module

public import Chord.PackedPlainSign

@[expose] public section

/-! The sum of absolute coefficients has a multiplicative upper bound.
It avoids a separate degree factor at every polynomial product. -/

namespace Chord.Packing.PackedPolynomialExpr

open MvPolynomial

def absSum : PackedPolynomialExpr → ℕ
  | .scalar n => n.natAbs
  | .coordinate _ => 1
  | .neg p => p.absSum
  | .add p q => p.absSum + q.absSum
  | .mul p q => p.absSum * q.absSum

noncomputable def majorant : PackedPolynomialExpr → BivariateIntegerPolynomial
  | .scalar n => C (n.natAbs : ℤ)
  | .coordinate i => X i
  | .neg p => p.majorant
  | .add p q => p.majorant + q.majorant
  | .mul p q => p.majorant * q.majorant

theorem abs_coeff_le_majorant (p : PackedPolynomialExpr) (e : Fin 2 →₀ ℕ) :
    |p.numerator.coeff e| ≤ p.majorant.coeff e := by
  induction p generalizing e with
  | scalar n =>
    simp only [numerator,majorant,coeff_C]
    split <;> simp
  | coordinate i =>
    simp only [numerator,majorant,coeff_X]
    split <;> simp
  | neg p ih => simpa only [numerator,majorant,MvPolynomial.coeff_neg,abs_neg] using ih e
  | add p q hp hq =>
    simp only [numerator,majorant,AddMonoidAlgebra.coeff_add]
    exact (abs_add_le _ _).trans (add_le_add (hp e) (hq e))
  | mul p q hp hq =>
    simp only [numerator,majorant,coeff_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro t _
    rw [abs_mul]
    exact mul_le_mul (hp t.1) (hq t.2) (abs_nonneg _) ((abs_nonneg _).trans (hp t.1))

private theorem eval_majorant (p : PackedPolynomialExpr) :
    p.majorant.eval (fun _ => 1) = (p.absSum : ℤ) := by
  induction p <;> simp [majorant,absSum, *]

theorem abs_coeff_le_absSum (p : PackedPolynomialExpr) (e : Fin 2 →₀ ℕ) :
    |p.numerator.coeff e| ≤ (p.absSum : ℤ) := by
  have hv (f : Fin 2 →₀ ℕ) : 0 ≤ p.majorant.coeff f :=
    (abs_nonneg _).trans (p.abs_coeff_le_majorant f)
  apply (p.abs_coeff_le_majorant e).trans
  rw [← eval_majorant,eval_eq']
  simp only [one_pow,Finset.prod_const_one,mul_one]
  by_cases he : e ∈ p.majorant.support
  · exact Finset.single_le_sum (fun f _ => hv f) he
  · rw [notMem_support_iff.mp he]
    exact Finset.sum_nonneg fun f _ => hv f

end Chord.Packing.PackedPolynomialExpr
