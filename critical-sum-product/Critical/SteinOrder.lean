module
public import Critical.BinParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree CrossMany
namespace Critical.Berry
variable {r k n t₀ : ℕ} {q s x y t z : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

open Critical.Edge

def left (z x : ℝ) := (1-Φ z)*ratio 0 x
def right (z x : ℝ) := (-Φ z)*ratio 1 x
def sol (z x : ℝ) := if x ≤ z then left z x else right z x
def drift (z x : ℝ) := x*sol z x

theorem join (z : ℝ) : left z z = right z z := by unfold left right ratio; ring

theorem onLeft (h : x ≤ z) : sol z x = left z x := ite_eq_left h

theorem onRight (h : z ≤ x) : sol z x = right z x := by
  rcases h.eq_or_lt with rfl|e
  · rw [onLeft le_rfl,join]
  exact ite_eq_right e.not_ge

theorem leftDeriv (z x : ℝ) :
    HasDerivAt (left z) (x*left z x+(1-Φ z)) x := by
  convert (ratio_deriv 0 x).const_mul (1-Φ z) using 1 <;> try rfl
  unfold left; ring

theorem rightDeriv (z x : ℝ) :
    HasDerivAt (right z) (x*right z x-Φ z) x := by
  convert (ratio_deriv 1 x).const_mul (-Φ z) using 1 <;> try rfl
  unfold right; ring

theorem leftMono (z : ℝ) : Monotone (fun x => x*left z x) := by
  apply monotone_of_deriv_nonneg (fun x => ((hasDerivAt_id' x).mul (leftDeriv z x)).differentiableAt)
  intro x
  rw [((hasDerivAt_id' x).mul (leftDeriv z x)).deriv]
  have a := mills_lower (-x)
  rw [show Φ (-x) = 1-Φ x by linarith [Phi_symm x],phi_neg,neg_sq] at a
  have b : 0 ≤ x*φ x+(1+x^2)*Φ x := by
    linarith only [(div_le_iff₀ (by positivity : 0 < 1+x^2)).mp (le_sub_iff_add_le'.mpr a)]
  have c := mul_nonneg (sub_nonneg.mpr (Phi_mem z).2.le) b
  unfold left ratio
  have := phi_pos x
  field_simp
  linarith only [c]

theorem rightMono (z : ℝ) : Monotone (fun x => x*right z x) := by
  apply monotone_of_deriv_nonneg (fun x => ((hasDerivAt_id' x).mul (rightDeriv z x)).differentiableAt)
  intro x
  rw [((hasDerivAt_id' x).mul (rightDeriv z x)).deriv]
  have a := mills_lower x
  have b : x*φ x ≤ (1+x^2)*(1-Φ x) := by
    linarith only [(div_le_iff₀ (by positivity : 0 < 1+x^2)).mp (le_sub_iff_add_le'.mpr a)]
  have c := mul_le_mul_of_nonneg_left b (Phi_mem z).1.le
  unfold right ratio
  have := phi_pos x
  field_simp
  linarith only [c]

theorem drift_mono (z : ℝ) : Monotone (drift z) := by
  intro x y h
  by_cases u : y ≤ z
  · rw [drift,drift,onLeft u,onLeft (h.trans u)]
    exact leftMono z h
  by_cases v : z ≤ x
  · rw [drift,drift,onRight v,onRight (v.trans h)]
    exact rightMono z h
  have a := le_of_not_ge v
  have b := le_of_not_ge u
  rw [drift,drift,onLeft a,onRight b]
  exact (leftMono z a).trans ((congrArg (z*·) (join z)).le.trans (rightMono z b))

theorem drift_range (z x : ℝ) : Φ z-1 ≤ drift z x ∧ drift z x ≤ Φ z := by
  have l (y : ℝ) (h : y ≤ z) : Φ z-1 ≤ drift z y := by
    rw [drift,onLeft h,left,ratio]
    have := phi_pos y
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr (Phi_mem z).2.le) (mills y).le]
  have r (y : ℝ) (h : z ≤ y) : drift z y ≤ Φ z := by
    have a := mills (-y)
    rw [phi_neg,show Φ (-y) = 1-Φ y by linarith [Phi_symm y]] at a
    rw [drift,onRight h,right,ratio]
    have := phi_pos y
    field_simp
    linarith only [mul_nonneg (Phi_mem z).1.le a.le]
  rcases le_total x z with h|h
  · exact ⟨l _ h,(drift_mono z h).trans (r _ le_rfl)⟩
  exact ⟨(l _ le_rfl).trans (drift_mono z h),r _ h⟩
end Critical.Berry
