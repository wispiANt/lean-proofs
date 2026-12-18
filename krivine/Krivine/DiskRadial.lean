module
public import Krivine.DiskDiff
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

noncomputable section
namespace Krivine.Disk
open Set

theorem radial_norm {x : ℝ} (hx : 0 ≤ x) (w : ℂ) :
    ‖(x:ℂ) * w‖ = x * ‖w‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]

theorem radial_lt {x : ℝ} {w : ℂ} (hx : x ∈ Icc (0:ℝ) 1)
    (hw : ‖w‖ < Real.pi / 2) : ‖(x:ℂ) * w‖ < Real.pi / 2 := by
  rw [radial_norm hx.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx.2).trans_lt hw

theorem primitive_lower {t : ℝ} {G : ℂ → ℂ}
    (ht : t ∈ Icc (0:ℝ) 1) (h0 : G 0 = 0)
    (hd : ∀ z, ‖z‖ < Real.pi / 2 → HasDerivAt G (D t z) z)
    {w : ℂ} (hw : ‖w‖ < Real.pi / 2) :
    Real.sin ‖w‖ + t * Real.sin ‖w‖ ^ 3 / 6 ≤ (G w / w).re * ‖w‖ := by
  by_cases hw0 : w = 0
  · simp [hw0]
  let f (x : ℝ) := (G (x*w) / w).re * ‖w‖ -
    (Real.sin (x*‖w‖) + t * Real.sin (x*‖w‖)^3 / 6)
  let d (x : ℝ) := ((D t (x*w)).re -
    Real.cos (x*‖w‖) * (1 + t * Real.sin (x*‖w‖)^2 / 2)) * ‖w‖
  have hf (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : HasDerivAt f (d x) x := by
    have hG : HasDerivAt (fun z : ℂ => G (z*w) / w) (D t (x*w)) (x:ℂ) := by
      have H := (hd _ (radial_lt hx hw)).comp (x:ℂ) ((hasDerivAt_id' (x:ℂ)).mul_const w)
      simpa [Function.comp_def, hw0] using H.div_const w
    have hs := (Real.hasDerivAt_sin (x*‖w‖)).comp x ((hasDerivAt_id' x).mul_const ‖w‖)
    have H := (hG.real_of_complex.mul_const ‖w‖).sub
      (hs.add (((hs.pow 3).const_mul t).div_const 6))
    unfold f d
    convert H using 1
    · rfl
    simp
    ring
  have hm : MonotoneOn f (Icc (0:ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc _ _)
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    have h := lower ht (radial_lt hx' hw)
    unfold Lower at h
    rw [radial_norm hx'.1] at h
    exact mul_nonneg (sub_nonneg.mpr h) (norm_nonneg _)
  have h := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa [f, h0, sub_nonneg] using h

end Krivine.Disk
