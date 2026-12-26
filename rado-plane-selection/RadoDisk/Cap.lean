module

public import RadoDisk.Halo
public import RadoDisk.Slice
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! A single enlarged disk outside the common central disk. -/

public section
noncomputable section
namespace DiskSelection
open MeasureTheory Real Metric Set

private theorem cap_radial {r t s d : ℝ} (hs : 13/20 ≤ s) (hs1 : s ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ 1+s) (ht : |t| ≤ π) (hr : 0 < r)
    (hp : Complex.polarCoord.symm (r,t) ∈
      closedBall (d : ℂ) (2+s) \ closedBall (0 : ℂ) (7/2)) :
    7/2 < r ∧ r ≤ roof (3+2*s) t ∧ |t| ≤ cutoff (3+2*s) := by
  obtain ⟨hin, hout⟩ := hp
  rw [mem_closedBall, dist_zero_right, Complex.norm_polarCoord_symm,
    abs_of_pos hr, not_le] at hout
  refine ⟨hout, radial_bound hs hs1 hout.le hd hd' ht ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hin
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hin 2
  rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm,
    Complex.norm_polarCoord_symm, abs_of_pos hr, Complex.normSq_ofReal,
    Complex.polarCoord_symm_apply] at hsq
  simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
    add_zero, sub_zero, mul_one] at hsq
  linarith

private theorem roof_floor {m t : ℝ} (hm : 7/2 ≤ m)
    (ht : |t| ≤ cutoff m) : 7/2 ≤ roof m t := by
  have hd : 0 < m - 1 := by linarith
  have h := pow_le_pow_left₀ (abs_nonneg _) ht 2
  unfold cutoff at h
  rw [sq_abs, Real.sq_sqrt (by have := sub_nonneg.mpr hm; positivity),
    le_div_iff₀ hd] at h
  unfold roof
  linarith

private theorem cutoff_lt_pi {m : ℝ} (hm : 7/2 ≤ m) : cutoff m < π := by
  have hd : 0 < m - 1 := by linarith
  have ha := sub_nonneg.mpr hm
  refine lt_trans (b := (3 : ℝ)) ?_ pi_gt_three
  unfold cutoff
  rw [Real.sqrt_lt (by positivity) (by norm_num), div_lt_iff₀ hd]
  linarith

private theorem cap_rotate (s : ℝ) (c : ℂ) :
    volume.real (closedBall c (2+s) \ closedBall (0 : ℂ) (7/2)) =
    volume.real (closedBall (‖c‖ : ℂ) (2+s) \ closedBall (0 : ℂ) (7/2)) := by
  let e := rotation (Circle.exp c.arg)
  have h : e (‖c‖ : ℂ) = c := by
    unfold e
    rw [rotation_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I, mul_comm,
      Complex.ofReal_cos, Complex.ofReal_sin, Complex.norm_mul_cos_add_sin_mul_I]
  have hp : e ⁻¹' (closedBall c (2+s) \ closedBall (0 : ℂ) (7/2)) =
      (closedBall (‖c‖ : ℂ) (2+s) \ closedBall (0 : ℂ) (7/2)) := by
    ext z
    simp only [mem_preimage, mem_sdiff, mem_closedBall, dist_zero_right, e.norm_map]
    rw [← show dist z (‖c‖ : ℂ) = dist (e z) c by
      simpa only [h] using (e.isometry.dist_eq z (‖c‖ : ℂ)).symm]
  rw [← e.measurePreserving.measureReal_preimage
    ((measurableSet_closedBall.diff measurableSet_closedBall).nullMeasurableSet), hp]

/-- Charge the portion of an enlarged disk outside the central disk, uniformly
over every allowed displacement of its center. -/
theorem cap_area {s : ℝ} {c : ℂ} (hs : 13/20 ≤ s) (hs1 : s ≤ 1) (hc : ‖c‖ ≤ 1+s) :
    volume.real (closedBall c (2+s) \ closedBall (0 : ℂ) (7/2)) ≤ π * charge s := by
  rw [cap_rotate]
  let S := closedBall (‖c‖ : ℂ) (2+s) \ closedBall (0 : ℂ) (7/2)
  have hS : MeasurableSet S := measurableSet_closedBall.diff measurableSet_closedBall
  have hb : ∀ z ∈ S, ‖z‖ ≤ 5 := by
    intro z hz
    have h := dist_triangle z (‖c‖ : ℂ) 0
    rw [dist_zero_right, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)] at h
    linarith [mem_closedBall.mp hz.1]
  obtain ⟨hi, he⟩ := polar_area hS hb
  let m := 3+2*s
  let T := cutoff m
  let f := fun t => ((roof m t)^2 - (7/2)^2)/2
  have hm : 7/2 ≤ m := by unfold m; linarith
  have ht : 0 ≤ T := Real.sqrt_nonneg _
  have ht' : T < π := cutoff_lt_pi hm
  have hf : Continuous f := by unfold f roof; fun_prop
  have hj : IntegrableOn ((Icc (-T) T).indicator f) (Ioo (-π) π) :=
    (hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self).indicator measurableSet_Icc
  rw [← he]
  apply le_trans (b := ∫ t in Ioo (-π) π, (Icc (-T) T).indicator f t)
  · apply setIntegral_mono_on hi hj measurableSet_Ioo
    intro t h
    have htπ : |t| ≤ π := (abs_lt.mpr h).le
    by_cases hx : t ∈ Icc (-T) T
    · rw [indicator_of_mem hx]
      apply slice_bound hS (by norm_num : (0 : ℝ) ≤ 7/2) (roof_floor hm (abs_le.mpr hx))
      intro r hr hp
      obtain ⟨h₁, h₂, _⟩ := cap_radial hs hs1 (norm_nonneg c) hc htπ hr hp
      exact ⟨h₁, h₂⟩
    · rw [indicator_of_notMem hx]
      suffices slice S t ≤ ((0:ℝ)^2-0^2)/2 by simpa using this
      apply slice_bound hS le_rfl le_rfl
      intro r hr hp
      exact False.elim (hx (abs_le.mp (cap_radial hs hs1 (norm_nonneg c) hc htπ hr hp).2.2))
  · rw [setIntegral_indicator measurableSet_Icc,
      inter_eq_self_of_subset_right (Icc_subset_Ioo (neg_lt_neg ht') ht'),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self ht)]
    exact halo_integral hs

end DiskSelection
