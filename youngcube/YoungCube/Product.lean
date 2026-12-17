module
public import YoungCube.Gap
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Real Set
namespace YoungCube

private theorem product_aux {P Q U V m h : ℝ}
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hh : 0 ≤ h)
    (h₁ : U^2 + 4*m^2*h ≤ P^2) (h₂ : V^2 + 4*h ≤ Q^2) :
    U*V + 4*m*h ≤ P*Q := by
  apply le_of_sq_le_sq _ (mul_nonneg hp hq)
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul h₁ h₂ (by positivity) (sq_nonneg _))
  nlinarith only [mul_nonneg hh (sq_nonneg (U-m*V))]

theorem reduce_axis {p q t u K : ℝ}
    (hp : 0 < p) (hp2 : p ≤ 2) (hq : 0 < q) (hq2 : q ≤ 2)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hle : cosh u ≤ cosh t) (hK : 1 ≤ K)
    (hax : ∀ v : ℝ, 0 ≤ v → 4 * cosh v + 2 ≤ K * (D p v * D q 0)) :
    4 * cosh t * cosh u + 2 ≤ K * (D p t * D q u) := by
  let m := cosh t / cosh u
  have hy := cosh_pos u
  have hm : 1 ≤ m := (one_le_div hy).2 hle
  let v := arcosh m
  have hv : 0 ≤ v := arcosh_nonneg hm
  have hv' : cosh v = m := cosh_arcosh hm
  have hx : m * cosh u = cosh t := div_mul_cancel₀ _ hy.ne'
  have hvt : v ≤ t := by
    apply (cosh_strictMonoOn.le_iff_le hv ht).mp
    rw [hv']
    nlinarith [one_le_cosh u]
  let h := cosh u ^ 2 - 1
  have hh : 0 ≤ h := by unfold h; nlinarith [one_le_cosh u]
  have h₁ := gap_mono hp hp2 hv ht hvt
  have h₂ := gap_mono hq hq2 (le_refl 0) hu hu
  dsimp only at h₁ h₂
  rw [hv', ← hx] at h₁
  rw [cosh_zero] at h₂
  have hb := product_aux (Dpos p t).le (Dpos q u).le hh
    (show D p v ^ 2 + 4*m^2*h ≤ D p t ^ 2 by unfold h; linarith)
    (show D q 0 ^ 2 + 4*h ≤ D q u ^ 2 by unfold h; linarith)
  have ha := hax v hv
  rw [hv'] at ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ K))
  rw [← hx]
  have hid : 4*(m*cosh u)*cosh u+2 = (4*m+2)+4*m*h := by unfold h; ring
  rw [hid, mul_add]
  exact add_le_add ha (le_mul_of_one_le_left (by have : 0 ≤ m := le_trans zero_le_one hm; positivity) hK)

end YoungCube
