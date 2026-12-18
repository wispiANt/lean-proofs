module
public import Krivine.AnalyticProbe

@[expose] public section

noncomputable section
namespace Probe
open PowerSeries Krivine
open Polynomial (ascPochhammer_smeval_eq_eval)

def F (t : ℂ) : PowerSeries ℂ := PowerSeries.mk fun k =>
  if k % 2 = 1 then
    t^(k/2) * (ascPochhammer ℂ (k/2)).eval (2⁻¹) / ((k/2).factorial : ℂ) / k
  else 0

theorem atomDerivative (t : ℂ) :
    derivative (F t) = subst (C t * X ^ 2) bin := by
  have hx : HasSubst ((X : PowerSeries ℂ) ^ 2) := .X_pow (by decide)
  have ht : HasSubst (t • (X : PowerSeries ℂ)) := by
    apply HasSubst.of_constantCoeff_zero'
    simp [smul_eq_C_mul]
  have e : subst (C t * X ^ 2) bin =
      subst ((X : PowerSeries ℂ)^2) (rescale t bin) := by
    rw [rescale_eq_subst, subst_comp_subst_apply ht hx, subst_smul hx, subst_X hx,
      smul_eq_C_mul]
  rw [e]
  ext n
  rw [coeff_derivative, coeff_subst_X_pow (by decide : 2 ≠ 0), F, coeff_mk]
  split
  · next h =>
    rw [ite_eq_left (by omega), coeff_rescale, bin, coeff_mk,
      show (n+1)/2 = n/2 by omega, ← Ring.multichoose_eq,
      Algebra.algebraMap_self, RingHom.id_apply]
    have hv := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (2⁻¹ : ℂ) (n/2)
    rw [nsmul_eq_mul, ascPochhammer_smeval_eq_eval] at hv
    rw [← hv, Nat.cast_add, Nat.cast_one]
    field_simp [Nat.factorial_ne_zero]
  · next h => rw [ite_eq_right (by omega), zero_mul]

theorem atom_exact (t : ℂ) :
    jet (fun w => Complex.cos w / Complex.sqrt (1 - t * Complex.sin w ^ 2)) =
    subst (jet Complex.sin) (derivative (F t)) * jet Complex.cos := by
  rw [atomDerivative, atom]

end Probe
