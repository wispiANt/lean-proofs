module
public import Krivine.DiskRadial
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Complex.HasPrimitives

@[expose] public section

noncomputable section
namespace Krivine.Disk
open Set

theorem exists_primitive {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ G : ℂ → ℂ, G 0 = 0 ∧ ∀ z, ‖z‖ < Real.pi / 2 → HasDerivAt G (D t z) z := by
  have h : DifferentiableOn ℂ (D t) (Metric.ball 0 (Real.pi / 2)) := by
    intro z hz
    have hw : ‖z‖ < Real.pi / 2 := by simpa [Metric.mem_ball] using hz
    exact (analyticAt_D ht hw).differentiableAt.differentiableWithinAt
  simpa only [Metric.mem_ball, dist_zero_right] using h.isExactOn_ball.with_val_at 0 0

theorem norm_cos_le_cosh (w : ℂ) : ‖Complex.cos w‖ ≤ Real.cosh ‖w‖ := by
  calc
    _ ≤ Real.cosh w.im := by
      rw [Real.cosh_eq, le_div_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm]
      have h := norm_add_le (Complex.exp (w * Complex.I)) (Complex.exp (-w * Complex.I))
      rw [← Complex.two_cos, norm_mul, Complex.norm_exp, Complex.norm_exp] at h
      simpa [add_comm] using h
    _ ≤ _ := Real.cosh_le_cosh.mpr (by rw [abs_norm]; exact Complex.abs_im_le_norm w)

theorem norm_sin_le_sinh (w : ℂ) : ‖Complex.sin w‖ ≤ Real.sinh ‖w‖ := by
  let f (x : ℝ) := Complex.sin (x * w)
  let d (x : ℝ) := Complex.cos (x * w) * w
  have hd (x : ℝ) : HasDerivAt f (d x) x := by
    have h := (Complex.hasDerivAt_sin (x*w)).comp (x:ℂ) ((hasDerivAt_id' (x:ℂ)).mul_const w)
    simpa [f, d, Function.comp_def] using h.comp_ofReal
  let b (x : ℝ) := Real.sinh (x * ‖w‖)
  let db (x : ℝ) := Real.cosh (x * ‖w‖) * ‖w‖
  have hb (x : ℝ) : HasDerivAt b (db x) x := by
    simpa [b, db, Function.comp_def] using
      (Real.hasDerivAt_sinh (x*‖w‖)).comp x ((hasDerivAt_id' x).mul_const ‖w‖)
  have hnorm (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) : ‖d x‖ ≤ db x := by
    unfold d db
    rw [norm_mul, ← radial_norm hx.1]
    exact mul_le_mul_of_nonneg_right (norm_cos_le_cosh _) (norm_nonneg _)
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).hasDerivWithinAt) (by simp [f,b] : ‖f 0‖ ≤ b 0)
    hb hnorm (right_mem_Icc.mpr zero_le_one)
  simpa [f, b] using h

theorem sinh_mul_le {x r : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hr : 0 ≤ r) :
    Real.sinh (x*r) ≤ x * Real.sinh r := by
  have hc : ConvexOn ℝ (Ici 0) Real.sinh := by
    apply convexOn_of_deriv2_nonneg' (convex_Ici _) Real.differentiable_sinh.differentiableOn
    · rw [Real.deriv_sinh]
      exact Real.differentiable_cosh.differentiableOn
    · intro y hy
      simpa [Function.iterate_succ_apply', Real.deriv_sinh, Real.deriv_cosh] using
        Real.sinh_nonneg_iff.mpr (show 0 ≤ y from hy)
  simpa using hc.2 (show r ∈ Ici (0:ℝ) from hr) (show (0:ℝ) ∈ Ici 0 by simp)
    hx.1 (sub_nonneg.mpr hx.2) (by ring : x + (1-x) = 1)

end Krivine.Disk
