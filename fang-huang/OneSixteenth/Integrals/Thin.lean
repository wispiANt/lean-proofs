module
public import OneSixteenth.Integrals.Parts
public import OneSixteenth.Integrals.Subst
public import OneSixteenth.Integrals.Sin
public import OneSixteenth.SmallGap.Wallis

@[expose] public section

/-! Step 3: `ThinIntegral'`. -/

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace FangHuang.SG.Int

/-- `E r = ∫_0^π G_r / sin² = 4 p √r H(r)` for `r ≥ 1`. -/
theorem E_eq {r : ℝ} (hr : 1 ≤ r) :
    ∫ x in (0:ℝ)..π, Gr r x / Real.sin x ^ 2 = 4 * (3/25) * √r * HH r := by
  rw [parts hr, halve, subst_sin hr, subst_scale hr]
  have hq : 0 < √r := Real.sqrt_pos.mpr (by linarith)
  field_simp
  rw [Real.sq_sqrt (by linarith)]; ring

theorem Pm_mul (m : ℕ) (s : ℝ) : Pm m s * s = 1 - (1 - 3/25 * s) ^ m := by
  unfold Pm
  rw [Finset.sum_mul, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  have h := add_pow (-(3/25 * s)) 1 m
  rw [Finset.sum_range_succ'] at h
  rw [show (1:ℝ) - 3/25 * s = -(3/25 * s) + 1 by ring, h]
  simp only [Nat.add_sub_cancel, one_pow, mul_one, pow_zero, Nat.choose_zero_right,
    Nat.cast_one, add_tsub_cancel_left]
  rw [sub_add_cancel_right, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [show 1 + k = k + 1 by ring, neg_pow (3/25 * s), mul_pow]
  ring

theorem thinIntegral' : ThinIntegral' := by
  intro r m hm hmr
  have hpi := Real.pi_pos
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hr : 1 ≤ r := le_trans hm1 hmr
  have hint : IntegrableOn (fun x => Gr r x / Real.sin x ^ 2) (Ioo 0 π) :=
    ((Gr_div_intervalIntegrable hr 0 π).1).mono_set Ioo_subset_Ioc_self
  obtain ⟨h1, h2⟩ := periodize_real (g := Gr r) (Gr_cont (by linarith)).measurable
    (Gr_nonneg (by linarith)) (fun x => by simp [Gr, Real.sin_add_pi])
    (fun x => by simp [Gr, Real.sin_pi_sub]) hint
  refine ⟨h1, ?_⟩
  have h2' : ∫ t in Ioi 0, (1 - (1 - 3/25 * Real.sin t ^ 2) ^ r) / t ^ 2 =
      (∫ x in (0:ℝ)..π, Gr r x / Real.sin x ^ 2) / 2 := by
    rw [intervalIntegral.integral_of_le hpi.le, integral_Ioc_eq_integral_Ioo]
    exact h2
  rw [h2', E_eq hr]
  have hP : ∫ x in (0:ℝ)..π, Pm m (Real.sin x ^ 2) =
      ∫ x in (0:ℝ)..π, Gr (m:ℝ) x / Real.sin x ^ 2 := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := volume) π)]
      with x hx hxI
    rw [uIoc_of_le hpi.le] at hxI
    have hlt : x < π := lt_of_le_of_ne hxI.2 (by simpa using hx)
    have hs := (Real.sin_pos_of_pos_of_lt_pi hxI.1 hlt).ne'
    rw [Gr, Real.rpow_natCast, ← Pm_mul]
    field_simp
  rw [hP, E_eq hm1]
  have hHH := HH_mono hm1 hmr
  have hsm : 0 < √(m:ℝ) := Real.sqrt_pos.mpr (by linarith)
  rw [Real.sqrt_div' _ (by linarith : (0:ℝ) ≤ m)]
  have hsr : 0 ≤ √r := Real.sqrt_nonneg _
  have : √r / √(m:ℝ) * (1 / π * (4 * (3/25) * √(m:ℝ) * HH m)) =
      (4 * (3/25) / π * √r) * HH m := by field_simp
  rw [this, show 2 / π * (4 * (3/25) * √r * HH r / 2) = (4 * (3/25) / π * √r) * HH r by ring]
  exact mul_le_mul_of_nonneg_left hHH (by positivity)

end FangHuang.SG.Int
