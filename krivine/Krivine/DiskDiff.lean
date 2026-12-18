module
public import Krivine.DiskLower

@[expose] public section

noncomputable section
namespace Krivine.Disk
open scoped ComplexConjugate

theorem norm_add_root {t : ℝ} {C T : ℂ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hC : 0 < C.re) (hT : 0 < T.re) (he : T ^ 2 = R t C) :
    ‖C‖ ≤ ‖C + T‖ := by
  have hq : 0 ≤ C.im*T.im := by
    apply nonneg_of_mul_nonneg_left _ hT
    rw [mul_assoc, mul_comm T.im, (components he).2]
    have := ht.1
    nlinarith only [show 0 ≤ t * C.re * C.im ^ 2 by positivity]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply, Complex.add_re, Complex.add_im]
  nlinarith only [hq, mul_pos hC hT, sq_nonneg T.re, sq_nonneg T.im]

theorem norm_mul_root {t c : ℝ} {C T : ℂ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hc : 0 < c) (hc1 : c ≤ 1) (ha : c ≤ C.re) (he : T ^ 2 = R t C) :
    c^2 ≤ ‖T‖ * ‖C‖ := by
  have hu := ha.trans (Complex.re_le_norm C)
  have h0 := ht.1
  have hm : c^2 ≤ 1-t+t*‖C‖^2 := by
    have hk : c^2 ≤ 1 := by nlinarith
    have hn : c^2 ≤ ‖C‖^2 := by gcongr
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hk),
      mul_le_mul_of_nonneg_left hn h0]
  have hr : c*c^2 ≤ ‖T‖^2*‖C‖ := by
    calc
      _ ≤ C.re * (1-t+t*‖C‖^2) := by gcongr; exact hc.le.trans ha
      _ = (R t C * conj C).re := by
        rw [Complex.mul_re, R_re, R_im, Complex.conj_re, Complex.conj_im,
          Complex.sq_norm, Complex.normSq_apply]
        ring
      _ ≤ ‖R t C * conj C‖ := Complex.re_le_norm _
      _ = _ := by rw [← he, norm_mul, norm_pow, RCLike.norm_conj]
  apply le_of_sq_le_sq _ (by positivity)
  calc
    (c^2)^2 = c*c^2*c := by ring
    _ ≤ (‖T‖^2 * ‖C‖)*‖C‖ := by gcongr
    _ = _ := by ring

theorem difference {t : ℝ} {w : ℂ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hw : ‖w‖ < Real.pi / 2) : Difference t w := by
  let C := Complex.cos w
  let T := Complex.sqrt (R t C)
  have hc := cos_pos hw
  have ha := cos_le_re hw
  have hC : 0 < C.re := hc.trans_le ha
  have hT : 0 < T.re := sqrt_re_pos (R_slit ht hC)
  have he : T^2 = R t C := sqrt_sq _
  have hd : Real.cos ‖w‖ ^ 2 ≤ ‖T * (C + T)‖ := by
    rw [norm_mul]
    exact (norm_mul_root ht hc (Real.cos_le_one _) ha he).trans
      (mul_le_mul_of_nonneg_left (norm_add_root ht hC hT he) (norm_nonneg T))
  have hn : T ≠ 0 := by intro h; simp [h] at hT
  have hEq : (C / T - 1) * (T * (C + T)) = ((t:ℂ)-1)*Complex.sin w ^ 2 := by
    calc
      _ = C ^ 2 - T ^ 2 := by field_simp; ring
      _ = _ := by
        rw [he, show C = Complex.cos w by rfl, R_cos]
        linear_combination Complex.sin_sq_add_cos_sq w
  unfold Difference D
  rw [← R_cos, le_div_iff₀ (sq_pos_of_pos hc)]
  change ‖C / T - 1‖ * _ ≤ _
  calc
    _ ≤ ‖C / T - 1‖ * ‖T * (C + T)‖ := by gcongr
    _ = _ := by
      rw [← norm_mul, hEq, norm_mul, norm_pow, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]

end Krivine.Disk
