module
public import Krivine.Goals

@[expose] public section

noncomputable section
open PowerSeries Filter Topology
namespace Krivine

theorem jet_zero (f : ℂ → ℂ) : constantCoeff (jet f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, jet, coeff_mk]
  simp

theorem jet_deriv (f : ℂ → ℂ) : derivative (jet f) = jet (deriv f) := by
  ext n
  rw [coeff_derivative, jet, jet, coeff_mk, coeff_mk, iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

theorem eq_of_derivative {P Q : PowerSeries ℂ}
    (h : derivative P = derivative Q) (hz : constantCoeff P = constantCoeff Q) :
    P = Q := by
  ext n
  cases n with
  | zero => simpa only [coeff_zero_eq_constantCoeff_apply] using hz
  | succ n =>
    have he := congrArg (coeff n) h
    rw [coeff_derivative, coeff_derivative] at he
    exact mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n : (n : ℂ) + 1 ≠ 0) he

theorem jet_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) : jet f = jet g := by
  ext n
  rw [jet, jet, coeff_mk, coeff_mk, h.iteratedDeriv_eq]

theorem jet_id : jet (fun x : ℂ => x) = X := by
  exact (Probe.same analyticAt_id).trans Probe.taylorSeries_id

theorem jet_one : jet (fun _ : ℂ => (1 : ℂ)) = 1 := by
  rw [Probe.same analyticAt_const, TauCeti.taylorSeries_const, map_one]

theorem sin_const : constantCoeff (jet Complex.sin) = 0 := by
  rw [jet_zero, Complex.sin_zero]

theorem sin_subst : HasSubst (jet Complex.sin) :=
  HasSubst.of_constantCoeff_zero' sin_const

theorem jet_slope_atom (t : ℂ) :
    derivative (subst (jet Complex.sin) (Probe.F t)) =
      jet (fun w => Complex.cos w / Complex.sqrt (1 - t * Complex.sin w ^ 2)) := by
  rw [derivative_subst sin_subst, jet_sin, Probe.atom_exact]

theorem atom_const (t : ℂ) : constantCoeff (Probe.F t) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, Probe.F, coeff_mk]
  simp

theorem sin_subst_const (f : PowerSeries ℂ) :
    constantCoeff (subst (jet Complex.sin) f) = constantCoeff f := by
  have h := constantCoeff_subst_of_constantCoeff_zero sin_const f
  rw [Algebra.algebraMap_self, RingHom.id_apply] at h
  exact h

end Krivine
