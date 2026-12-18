module
public import Krivine.DiskDefs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

noncomputable section
namespace Krivine.Disk

theorem cos_pos {w : ℂ} (hw : ‖w‖ < Real.pi / 2) : 0 < Real.cos ‖w‖ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [norm_nonneg w], hw⟩

theorem cos_le_re {w : ℂ} (hw : ‖w‖ < Real.pi / 2) :
    Real.cos ‖w‖ ≤ (Complex.cos w).re := by
  have hc : (Complex.cos w).re = Real.cos w.re * Real.cosh w.im := by
    conv_lhs => rw [← Complex.re_add_im w]
    rw [Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I]
    simp [Complex.cos_ofReal_re]
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg w.re)
    (by linarith [Real.pi_pos] : ‖w‖ ≤ Real.pi) (Complex.abs_re_le_norm w)
  rw [Real.cos_abs] at h
  rw [hc]
  exact h.trans (le_mul_of_one_le_right ((cos_pos hw).le.trans h) (Real.one_le_cosh _))

def R (t : ℝ) (C : ℂ) : ℂ := 1 - (t : ℂ) + (t : ℂ) * C ^ 2

theorem R_cos (t : ℝ) (w : ℂ) :
    R t (Complex.cos w) = 1 - (t:ℂ) * Complex.sin w ^ 2 := by
  unfold R
  linear_combination (t:ℂ) * Complex.sin_sq_add_cos_sq w

theorem R_re (t : ℝ) (C : ℂ) :
    (R t C).re = 1 - t + t * (C.re ^ 2 - C.im ^ 2) := by
  simp [R, sq]

theorem R_im (t : ℝ) (C : ℂ) :
    (R t C).im = 2 * t * C.re * C.im := by
  simp [R, sq]
  ring

theorem R_slit {t : ℝ} {C : ℂ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hC : 0 < C.re) :
    R t C ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, R_re, R_im]
  rcases ht.1.eq_or_lt with h | h
  · left; simp [← h]
  by_cases hB : C.im = 0
  · left; rw [hB, zero_pow (by decide : 2 ≠ 0), sub_zero]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (by positivity)
  right
  exact mul_ne_zero (by positivity) hB

theorem sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  rw [Complex.sqrt, ← Complex.cpow_mul_nat]
  norm_num

theorem sqrt_re_pos {z : ℂ} (h : z ∈ Complex.slitPlane) : 0 < (Complex.sqrt z).re := by
  have hnn : 0 ≤ (Complex.sqrt z).re := by
    rw [Complex.sqrt, Complex.cpow_inv_two_re]
    exact Real.sqrt_nonneg _
  refine hnn.lt_of_ne fun he => ?_
  rw [Complex.mem_slitPlane_iff, ← sqrt_sq z, sq] at h
  simp [← he] at h
  nlinarith

theorem analyticAt_D {t : ℝ} {w : ℂ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hw : ‖w‖ < Real.pi / 2) : AnalyticAt ℂ (D t) w := by
  have h := R_slit ht ((cos_pos hw).trans_le (cos_le_re hw))
  rw [R_cos] at h
  have hh := sqrt_re_pos h
  have hn : Complex.sqrt (1 - (t : ℂ) * Complex.sin w ^ 2) ≠ 0 := by
    intro he
    simp [he] at hh
  unfold D
  exact Complex.analyticAt_cos.div
    ((analyticAt_const.sub (analyticAt_const.mul (Complex.analyticAt_sin.pow 2))).cpow
      analyticAt_const h) hn

end Krivine.Disk
