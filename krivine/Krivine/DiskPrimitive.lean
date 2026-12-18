module
public import Krivine.Primitive

@[expose] public section

noncomputable section
namespace Krivine.Disk
open Set

theorem radial_difference {t : ℝ} {w : ℂ} {x : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hw : ‖w‖ < Real.pi / 2) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖D t (x*w) - 1‖ ≤ (1-t) * (Real.sinh ‖w‖ / Real.cos ‖w‖)^2 * x^2 := by
  have h := difference ht (radial_lt hx hw)
  unfold Difference at h
  have hs : ‖Complex.sin (x*w)‖ ≤ x * Real.sinh ‖w‖ := by
    refine (norm_sin_le_sinh _).trans ?_
    rw [radial_norm hx.1]
    exact sinh_mul_le hx (norm_nonneg _)
  have hc : Real.cos ‖w‖ ≤ Real.cos ‖(x:ℂ)*w‖ := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi (norm_nonneg _) (by linarith [Real.pi_pos])
    rw [radial_norm hx.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hx.2
  have h0 := cos_pos hw
  have hd := sub_nonneg.mpr ht.2
  refine h.trans ?_
  calc
    _ ≤ (1-t) * (x * Real.sinh ‖w‖)^2 / Real.cos ‖w‖^2 := by gcongr
    _ = _ := by rw [div_pow]; ring

theorem primitive_difference {t : ℝ} {G : ℂ → ℂ}
    (ht : t ∈ Icc (0:ℝ) 1) (h0 : G 0 = 0)
    (hd : ∀ z, ‖z‖ < Real.pi / 2 → HasDerivAt G (D t z) z)
    {w : ℂ} (hw : ‖w‖ < Real.pi / 2) :
    ‖G w - w‖ ≤ (1-t) * (Real.sinh ‖w‖ / Real.cos ‖w‖)^2 * ‖w‖ / 3 := by
  let f (x : ℝ) := G (x*w) - x*w
  let d (x : ℝ) := (D t (x*w)-1)*w
  have hf (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : HasDerivAt f (d x) x := by
    have h := ((hd _ (radial_lt hx hw)).comp (x:ℂ)
      ((hasDerivAt_id' (x:ℂ)).mul_const w)).sub ((hasDerivAt_id' (x:ℂ)).mul_const w)
    simpa [f, d, Function.comp_def, sub_mul] using h.comp_ofReal
  let m := (1-t) * (Real.sinh ‖w‖ / Real.cos ‖w‖)^2 * ‖w‖
  let b (x : ℝ) := m * x^3 / 3
  let db (x : ℝ) := m * x^2
  have hb (x : ℝ) : HasDerivAt b (db x) x := by
    have h := ((((hasDerivAt_id' x).pow 3).const_mul m).div_const 3)
    unfold b db
    convert h using 1
    norm_num
    ring
  have hnorm (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) : ‖d x‖ ≤ db x := by
    unfold d db m
    rw [norm_mul, mul_right_comm _ ‖w‖]
    exact mul_le_mul_of_nonneg_right (radial_difference ht hw ⟨hx.1, hx.2.le⟩) (norm_nonneg _)
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (by simp [f,b,h0] : ‖f 0‖ ≤ b 0) hb hnorm (right_mem_Icc.mpr zero_le_one)
  simpa [f, b, m] using h

end Krivine.Disk
