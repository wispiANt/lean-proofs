module
public import Krivine.DiskComplex

@[expose] public section

noncomputable section
namespace Krivine.Disk

/-- Separate real and imaginary parts of the principal root equation. -/
theorem components {t : ℝ} {C T : ℂ} (he : T ^ 2 = R t C) :
    T.re ^ 2 - T.im ^ 2 = 1 - t + t * (C.re ^ 2 - C.im ^ 2) ∧
    T.re * T.im = t * C.re * C.im := by
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  rw [R_re, sq, Complex.mul_re] at hr
  rw [R_im, sq, Complex.mul_im] at hi
  constructor <;> nlinarith

theorem upper_im_sq {a b p q t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hp : 0 < p)
    (hr : p ^ 2 - q ^ 2 = 1 - t + t * (a ^ 2 - b ^ 2)) (hi : p*q = t*a*b) :
    q^2 ≤ t*b^2 := by
  have ht0 := ht.1
  have hk : (p^2+t*b^2)*(t*b^2-q^2) = t*b^2*(1-t) := by
    linear_combination (t*b^2)*hr - (p*q+t*a*b)*hi
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < p^2+t*b^2)
  rw [hk]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr ht.2)

/-- Algebraic estimate of the real part before restricting to the circle. -/
theorem lower_ratio {t : ℝ} {C T : ℂ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hC : 0 < C.re) (hT : 0 < T.re) (he : T ^ 2 = R t C) :
    C.re / T.re ≤ (C / T).re ∧ T.re ^ 2 ≤ 1 - t + t * C.re ^ 2 := by
  obtain ⟨hr, hi⟩ := components he
  have hq := upper_im_sq ht hT hr hi
  constructor
  · rw [Complex.div_re, ← add_div, Complex.normSq_apply]
    rw [div_le_div_iff₀ hT (by nlinarith : 0 < T.re * T.re + T.im * T.im)]
    have h := mul_le_mul_of_nonneg_left hq hC.le
    nlinarith only [h, congrArg (fun z : ℝ => C.im*z) hi]
  · linarith

theorem lower_real {a p c s t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hp : 0 < p) (hc : 0 < c) (hac : c ≤ a)
    (he : s^2 + c^2 = 1) (hup : p^2 ≤ 1 - t + t * a^2) :
    c * (1 + t*s^2/2) ≤ a / p := by
  have h0 := ht.1
  have hj : (c*p)^2 ≤ a^2 * (1 - t*s^2) := by
    calc
      _ ≤ c^2*(1-t+t*a^2) := by rw [mul_pow]; gcongr
      _ = c^2*(1-t)+a^2*(t*c^2) := by ring
      _ ≤ a^2*(1-t)+a^2*(t*c^2) := by
        have hd := sub_nonneg.mpr ht.2
        gcongr
      _ = _ := by linear_combination (a^2*t)*he
  have hk : (1-t*s^2)*(1+t*s^2/2)^2 ≤ 1 := by
    have hu : 0 ≤ (t*s^2)^2*(3+t*s^2) := by positivity
    linarith only [hu]
  rw [le_div_iff₀ hp, mul_right_comm]
  apply le_of_sq_le_sq _ (hc.le.trans hac)
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right hj (sq_nonneg _)).trans
    (by rw [mul_assoc]; exact mul_le_of_le_one_right (sq_nonneg _) hk)

theorem lower {t : ℝ} {w : ℂ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hw : ‖w‖ < Real.pi / 2) : Lower t w := by
  have hc := cos_pos hw
  have ha := cos_le_re hw
  have hp := sqrt_re_pos (R_slit ht (hc.trans_le ha))
  obtain ⟨h₁, h₂⟩ := lower_ratio ht (hc.trans_le ha) hp (sqrt_sq _)
  unfold Lower D
  rw [← R_cos]
  exact (lower_real ht hp hc ha (Real.sin_sq_add_cos_sq _) h₂).trans h₁

end Krivine.Disk
