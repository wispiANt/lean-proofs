module

public import FixedProof.Critical.Simplex

@[expose] public section

/-! The rectangle integral, normalized, increases with the first exponent and decreases with the second. -/
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
namespace Critical
noncomputable section
variable {a a' b b' h q : ℝ}

theorem pow_int (ha : 0 < a) (hq : 0 < q) {K : ℝ → ℝ} (hK : ContinuousOn K (Icc 0 q)) :
    IntervalIntegrable (fun X => X^(a-1) * K X) volume 0 q :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn (by rwa [uIcc_of_le hq.le])

theorem pow_total (ha : 0 < a) : ∫ X in (0:ℝ)..q, X^(a-1) = q^a/a := by
  rw [integral_rpow (.inl (by linarith)), sub_add_cancel, Real.zero_rpow ha.ne', sub_zero]

/-- The law with density `a X^(a-1) / q^a` on `[0, q]` moves up with `a`. -/
theorem power_law_mono (ha : 0 < a) (haa : a ≤ a') (hq : 0 < q) {K : ℝ → ℝ} (hK : ContinuousOn K (Icc 0 q))
    (hm : MonotoneOn K (Icc 0 q)) :
    a/q^a * ∫ X in (0:ℝ)..q, X^(a-1) * K X ≤ a'/q^a' * ∫ X in (0:ℝ)..q, X^(a'-1) * K X := by
  rcases haa.eq_or_lt with rfl | hlt
  · rfl
  have ha' : 0 < a' := ha.trans hlt
  have p1 := Real.rpow_pos_of_pos hq a
  have p2 := Real.rpow_pos_of_pos hq a'
  set s := a'-a with hs
  have s0 : 0 < s := sub_pos.mpr hlt
  set x0 := q*(a/a')^(1/s) with hx0
  have frac : 0 < a/a' := div_pos ha ha'
  have hx0p : 0 < x0 := mul_pos hq (Real.rpow_pos_of_pos frac _)
  have hx0q : x0 ≤ q := mul_le_of_le_one_right hq.le
    (Real.rpow_le_one frac.le ((div_le_one ha').mpr haa) (by positivity))
  have x0s : a'/q^a' * x0^s = a/q^a := by
    rw [hx0, Real.mul_rpow hq.le (Real.rpow_nonneg frac.le _), ← Real.rpow_mul frac.le, one_div_mul_cancel s0.ne',
      Real.rpow_one, hs, Real.rpow_sub hq]
    field_simp
  have i1 := (pow_int ha hq hK).const_mul (a/q^a)
  have i2 := (pow_int ha' hq hK).const_mul (a'/q^a')
  have j1 := (pow_int ha hq (K := fun _ => K x0) continuousOn_const).const_mul (a/q^a)
  have j2 := (pow_int ha' hq (K := fun _ => K x0) continuousOn_const).const_mul (a'/q^a')
  have key : 0 ≤ ∫ X in (0:ℝ)..q, ((a'/q^a' * (X^(a'-1) * K X) - a/q^a * (X^(a-1) * K X))
      - (a'/q^a' * (X^(a'-1) * K x0) - a/q^a * (X^(a-1) * K x0))) := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hq.le
    have : ∀ᵐ y : ℝ, y ≠ 0 := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae this] with X hX hne
    have hX0 : 0 < X := lt_of_le_of_ne hX.1 (Ne.symm hne)
    have e : X^(a'-1) = X^(a-1) * X^s := by rw [← Real.rpow_add hX0]; congr 1; rw [hs]; ring
    have f : (a'/q^a' * (X^(a'-1) * K X) - a/q^a * (X^(a-1) * K X))
      - (a'/q^a' * (X^(a'-1) * K x0) - a/q^a * (X^(a-1) * K x0)) =
        X^(a-1) * (a'/q^a') * ((X^s - x0^s) * (K X - K x0)) := by rw [e, ← x0s]; ring
    simp only [Pi.zero_apply]
    rw [f]
    refine mul_nonneg (mul_nonneg (Real.rpow_nonneg hX0.le _) (by positivity)) ?_
    rcases le_total X x0 with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow hX0.le hle s0.le))
        (sub_nonpos.mpr (hm hX ⟨hx0p.le,hx0q⟩ hle))
    · exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hx0p.le hle s0.le))
        (sub_nonneg.mpr (hm ⟨hx0p.le,hx0q⟩ hX hle))
  rw [intervalIntegral.integral_sub (i2.sub i1) (j2.sub j1), intervalIntegral.integral_sub i2 i1,
    intervalIntegral.integral_sub j2 j1] at key
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, pow_total ha, pow_total ha'] at key
  have e1 : a'/q^a' * (q^a'/a' * K x0) = K x0 := by field_simp
  have e2 : a/q^a * (q^a/a * K x0) = K x0 := by field_simp
  rw [e1,e2] at key
  linarith

theorem rect_inner {Y : ℝ} (ha : 0 < a) (hq : 0 < q) (h0 : 0 < Y) (h1 : Y < 1-q) :
    ∫⁻ X in Ioc 0 q, ENNReal.ofReal (diri a b h X Y) =
      ENNReal.ofReal (Y^(b-1) * ∫ X in (0:ℝ)..q, X^(a-1) * (1-Y-X)^(h-1)) := by
  have hK : ContinuousOn (fun X => (1-Y-X)^(h-1)) (Icc 0 q) := 
    ContinuousOn.rpow_const (by fun_prop) fun X hX => .inl (ne_of_gt (by linarith [hX.2]))
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hq.le, ofReal_integral_eq_lintegral_ofReal]
  · refine setLIntegral_congr_fun measurableSet_Ioc fun X hX => ?_
    simp only [diri]
    rw [show 1-X-Y = 1-Y-X by ring]; ring_nf
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hq.le).mp ((pow_int ha hq hK).const_mul _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with X hX
    exact mul_nonneg (Real.rpow_nonneg h0.le _) (mul_nonneg (Real.rpow_nonneg hX.1.le _)
      (Real.rpow_nonneg (by linarith [hX.2]) _))

theorem rect_mono (hq : 0 < q) (hq1 : q < 1) (ha : 0 < a) (haa : a ≤ a') (hb : b' ≤ b) (hh : h ≤ 1) :
    ENNReal.ofReal (a/q^a/(1-q)^b) * rect q a b h ≤ ENNReal.ofReal (a'/q^a'/(1-q)^b') * rect q a' b' h := by
  have ha' : 0 < a' := ha.trans_le haa
  have hp : 0 < 1-q := sub_pos.mpr hq1
  unfold rect
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun Y hY => ?_
  rw [rect_inner ha hq hY.1 hY.2, rect_inner ha' hq hY.1 hY.2, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h0 := hY.1
  have hK : ContinuousOn (fun X => (1-Y-X)^(h-1)) (Icc 0 q) := 
    ContinuousOn.rpow_const (by fun_prop) fun X hX => .inl (ne_of_gt (by linarith [hX.2,hY.2]))
  have hm : MonotoneOn (fun X => (1-Y-X)^(h-1)) (Icc 0 q) := fun X hX X' hX' hle =>
    Real.rpow_le_rpow_of_nonpos (by linarith [hX'.2,hY.2]) (by linarith) (by linarith)
  have m := power_law_mono ha haa hq hK hm
  have pos : 0 ≤ ∫ X in (0:ℝ)..q, X^(a-1) * (1-Y-X)^(h-1) :=
    intervalIntegral.integral_nonneg hq.le fun X hX => mul_nonneg (Real.rpow_nonneg hX.1 _)
      (Real.rpow_nonneg (by linarith [hX.2,hY.2]) _)
  have w : Y^(b-1)/(1-q)^b ≤ Y^(b'-1)/(1-q)^b' := by
    have e1 : Y^(b-1) = Y^(b'-1) * Y^(b-b') := by rw [← Real.rpow_add h0]; ring_nf
    have e2 : (1-q)^b = (1-q)^b' * (1-q)^(b-b') := by rw [← Real.rpow_add hp]; ring_nf
    rw [e1,e2, mul_div_mul_comm]
    refine mul_le_of_le_one_right (by positivity) ?_
    exact (div_le_one (by positivity)).mpr (Real.rpow_le_rpow h0.le hY.2.le (sub_nonneg.mpr hb))
  calc _ = Y^(b-1)/(1-q)^b * (a/q^a * ∫ X in (0:ℝ)..q, X^(a-1) * (1-Y-X)^(h-1)) := by ring
    _ ≤ Y^(b'-1)/(1-q)^b' * (a'/q^a' * ∫ X in (0:ℝ)..q, X^(a'-1) * (1-Y-X)^(h-1)) := by gcongr
    _ = _ := by ring

theorem rect_lower (hq : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hb : 0 < b) (hh : h ≤ 1) :
    ENNReal.ofReal (q^a/a * ((1-q)^b/b)) ≤ rect q a b h := by
  have hp : 0 < 1-q := sub_pos.mpr hq1
  have e : ENNReal.ofReal (q^a/a * ((1-q)^b/b)) = ∫⁻ Y in Ioo 0 (1-q), ENNReal.ofReal (Y^(b-1) * (q^a/a)) := by
    rw [← pow_total hb, mul_comm, ← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le hp.le,
      integral_Ioc_eq_integral_Ioo, ofReal_integral_eq_lintegral_ofReal]
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hp.le).mp
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_const _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with Y hY
      exact mul_nonneg (Real.rpow_nonneg hY.1.le _) (by positivity)
  rw [e]
  refine setLIntegral_mono' measurableSet_Ioo fun Y hY => ?_
  rw [rect_inner ha hq hY.1 hY.2, ← pow_total ha]
  apply ENNReal.ofReal_le_ofReal
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hY.1.le _)
  have hK : ContinuousOn (fun X => (1-Y-X)^(h-1)) (Icc 0 q) := 
    ContinuousOn.rpow_const (by fun_prop) fun X hX => .inl (ne_of_gt (by linarith [hX.2,hY.2]))
  refine intervalIntegral.integral_mono_on hq.le (intervalIntegral.intervalIntegrable_rpow' (by linarith)) (pow_int ha hq hK) fun X hX => ?_
  exact le_mul_of_one_le_right (Real.rpow_nonneg hX.1 _)
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith [hX.2,hY.2]) (by linarith [hX.1,hY.1]) (by linarith))
end
end Critical
