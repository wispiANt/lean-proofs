module

public import FixedProof.Corner.CubeLog

@[expose] public section

/-! Theorem 8 (b), third part. The derivative of `cdf q M` at `x`, times the complete beta integral, is the limit of
`Kn M n (x+1) (M-x) q`. No digamma function is needed: the constant is fixed by the vanishing of `Kn` at both ends. -/
open MeasureTheory Set Filter Critical ProbabilityTheory
open scoped Topology
namespace Corner.Cube
noncomputable section
variable {q a b : ℝ} {n : ℕ}

theorem ae_one : ∀ᵐ z : ℝ, z ≠ 1 := compl_mem_ae_iff.mpr (measure_singleton _)

def dlog (a b y : ℝ) : ℝ := dens a b y * (Real.log y - Real.log (1-y))

@[fun_prop] theorem dlog_meas (a b : ℝ) : Measurable (dlog a b) := by unfold dlog; fun_prop

theorem log_bound {y e : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) (he : 0 < e) : y^(2*e-1) * |Real.log y| ≤ 1/e * y^(e-1) := by
  have := (Real.abs_log_mul_self_rpow_lt y e h0 h1 he).le
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos h0 _)] at this
  rw [show 2*e-1 = e + (e-1) by ring, Real.rpow_add h0]
  have p := Real.rpow_pos_of_pos h0 (e-1)
  calc _ = (|Real.log y| * y^e) * y^(e-1) := by ring
    _ ≤ _ := by gcongr

theorem dlog_int (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable (dlog a b) volume 0 1 := by
  have i1 := (dens_int (a := a/2) (b := b) (by linarith) hb).const_mul (1/(a/2))
  have i2 := (dens_int (a := a) (b := b/2) ha (by linarith)).const_mul (1/(b/2))
  refine (i1.add i2).mono_fun (dlog_meas a b).aestronglyMeasurable ?_
  rw [uIoc_of_le zero_le_one]
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae ae_one] with y hy hne
  have h0 := hy.1
  have h1 : 0 < 1-y := sub_pos.mpr (lt_of_le_of_ne hy.2 hne)
  have l1 := log_bound h0 hy.2 (show 0 < a/2 by linarith)
  have l2 := log_bound h1 (by linarith) (show 0 < b/2 by linarith)
  rw [show 2*(a/2) = a by ring] at l1
  rw [show 2*(b/2) = b by ring] at l2
  have p1 := Real.rpow_pos_of_pos h0 (a-1)
  have p2 := Real.rpow_pos_of_pos h1 (b-1)
  have p3 := Real.rpow_pos_of_pos h0 (a/2-1)
  have p4 := Real.rpow_pos_of_pos h1 (b/2-1)
  refine le_trans ?_ (le_abs_self _)
  rw [Real.norm_eq_abs, dlog, abs_mul, abs_of_pos (dens_pos h0 (by linarith))]
  simp only [Pi.add_apply, dens]
  calc _ ≤ y^(a-1)*(1-y)^(b-1)*(|Real.log y| + |Real.log (1-y)|) := by gcongr; exact abs_sub _ _
    _ = (y^(a-1)*|Real.log y|)*(1-y)^(b-1) + y^(a-1)*((1-y)^(b-1)*|Real.log (1-y)|) := by ring
    _ ≤ (1/(a/2)*y^(a/2-1))*(1-y)^(b-1) + y^(a-1)*(1/(b/2)*(1-y)^(b/2-1)) := by gcongr
    _ = _ := by ring

theorem dlog_sub (ha : 0 < a) (hb : 0 < b) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (dlog a b) volume x y :=
  (dlog_int ha hb).mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le zero_le_one])
    (by rwa [uIcc_of_le zero_le_one]))

/-- `Critical.inc_diff` with the value of the derivative (same proof). -/
theorem inc_par (hq : 0 < q) (hq1 : q < 1) {M x : ℝ} (hx : x < M) :
    HasDerivAt (fun x => inc q (x+1) (M-x)) (∫ y in q..1, dlog (x+1) (M-x) y) x := by
  set b := M-x with hb
  have hb0 : 0 < b := sub_pos.mpr hx
  set A := |x|+b with hA
  let K := q^(-A)
  have hlog : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq hq1)
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := q) (b := 1)
    (F := fun z y => dens (z+1) (M-z) y) (F' := fun z y => dens (z+1) (M-z) y * (Real.log y - Real.log (1-y)))
    (x₀ := x) (s := Metric.ball x (b/2)) (bound := fun y => K*(-Real.log q)*dens 1 (b/2) y + K*(4/b)*dens 1 (b/4) y)
    (Metric.ball_mem_nhds _ (by positivity)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact h.2
  · exact .of_forall fun z => (dens_meas _ _).aestronglyMeasurable
  · exact upper_int hq hq1.le hb0
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · have : ∀ᵐ y : ℝ, y ≠ 1 := ae_one
    filter_upwards [this] with y hne hy z hz
    rw [uIoc_of_le hq1.le] at hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
    have h0 : 0 < y := hq.trans hy.1
    have hy1 : y < 1 := lt_of_le_of_ne hy.2 hne
    have h1 : 0 < 1-y := sub_pos.mpr hy1
    have k1 : y^z ≤ K := by
      calc y^z ≤ y^(-A) := Real.rpow_le_rpow_of_exponent_ge h0 hy1.le (by
              have := neg_abs_le x; rw [hA]; linarith [hz.1])
        _ ≤ K := Real.rpow_le_rpow_of_nonpos hq hy.1.le (by rw [hA]; have := abs_nonneg x; linarith)
    have k2 : (1-y)^(M-z-1) ≤ (1-y)^(b/2-1) :=
      Real.rpow_le_rpow_of_exponent_ge h1 (by linarith) (by rw [hb]; rw [hb] at hz; linarith [hz.2])
    have k3 : |Real.log y| ≤ -Real.log q := by
      rw [abs_of_neg (Real.log_neg h0 hy1)]
      exact neg_le_neg (Real.log_le_log hq hy.1.le)
    have k4 : (1-y)^(b/2-1) * |Real.log (1-y)| ≤ 4/b * (1-y)^(b/4-1) := by
      have := (Real.abs_log_mul_self_rpow_lt (1-y) (b/4) h1 (by linarith) (by positivity)).le
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos h1 _)] at this
      rw [show b/2-1 = b/4 + (b/4-1) by ring, Real.rpow_add h1]
      calc _ = (|Real.log (1-y)| * (1-y)^(b/4)) * (1-y)^(b/4-1) := by ring
        _ ≤ 1/(b/4) * (1-y)^(b/4-1) := by gcongr
        _ = _ := by field_simp
    have p1 := Real.rpow_pos_of_pos h0 z
    have p2 := Real.rpow_pos_of_pos h1 (M-z-1)
    have p3 := Real.rpow_pos_of_pos h1 (b/2-1)
    have pK : 0 < K := Real.rpow_pos_of_pos hq _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (dens_pos h0 hy1)]
    unfold dens
    rw [add_sub_cancel_right, sub_self, Real.rpow_zero, one_mul]
    calc y^z * (1-y)^(M-z-1) * |Real.log y - Real.log (1-y)|
        ≤ K * (1-y)^(b/2-1) * (|Real.log y| + |Real.log (1-y)|) := by
          gcongr
          exact abs_sub _ _
      _ = K * (1-y)^(b/2-1) * |Real.log y| + K * ((1-y)^(b/2-1) * |Real.log (1-y)|) := by ring
      _ ≤ K * (1-y)^(b/2-1) * (-Real.log q) + K * (4/b * (1-y)^(b/4-1)) := by gcongr
      _ = _ := by ring
  · exact ((upper_int hq hq1.le (by positivity)).const_mul _).add ((upper_int hq hq1.le (by positivity)).const_mul _)
  · have : ∀ᵐ y : ℝ, y ≠ 1 := ae_one
    filter_upwards [this] with y hne hy z _
    rw [uIoc_of_le hq1.le] at hy
    have h0 : 0 < y := hq.trans hy.1
    have h1 : 0 < 1-y := sub_pos.mpr (lt_of_le_of_ne hy.2 hne)
    have d1 := ((((hasDerivAt_id z).add_const 1).sub_const 1).const_rpow h0)
    have d2 := (((((hasDerivAt_id z).const_sub M).sub_const 1)).const_rpow h1)
    refine (d1.mul d2).congr_deriv ?_
    simp only [dens, id]; ring


theorem low_refl (a b q : ℝ) : ∫ y in (0:ℝ)..q, dens a b y = inc (1-q) b a := by
  have := intervalIntegral.integral_comp_sub_left (a := 0) (b := q) (dens b a) 1
  rw [sub_zero] at this
  unfold inc
  rw [← this]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [dens]; rw [sub_sub_cancel]; ring

theorem low_refl_log (a b q : ℝ) : ∫ y in (0:ℝ)..q, dlog a b y = -∫ y in (1-q)..1, dlog b a y := by
  have := intervalIntegral.integral_comp_sub_left (a := 0) (b := q) (dlog b a) 1
  rw [sub_zero] at this
  rw [← this, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [dlog, dens]; rw [sub_sub_cancel]; ring

theorem beta_par {M x : ℝ} (h0 : -1 < x) (hx : x < M) :
    HasDerivAt (fun x => beta (x+1) (M-x)) (∫ y in (0:ℝ)..1, dlog (x+1) (M-x) y) x := by
  have ha : 0 < x+1 := by linarith
  have hb : 0 < M-x := by linarith
  have q1 : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have l0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have l1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have d1 := inc_par (q := 1/2) (M := M) (x := x) (by norm_num) (by norm_num) hx
  have d2 := (inc_par (q := 1/2) (M := M) (x := M-1-x) (by norm_num) (by norm_num) (by linarith)).comp x
    ((hasDerivAt_id x).const_sub (M-1))
  have e : (fun x => beta (x+1) (M-x)) =ᶠ[𝓝 x]
      fun x => inc (1/2) (x+1) (M-x) + inc (1/2) (M-1-x+1) (M-(M-1-x)) := by
    filter_upwards [Ioo_mem_nhds h0 hx] with y hy
    rw [← full (by linarith [hy.1]) (by linarith [hy.2]),
      ← intervalIntegral.integral_add_adjacent_intervals (sub_int (by linarith [hy.1]) (by linarith [hy.2]) l0 q1)
        (sub_int (by linarith [hy.1]) (by linarith [hy.2]) q1 l1), low_refl, add_comm]
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num, show M-1-y+1 = M-y by ring, show M-(M-1-y) = y+1 by ring]; rfl
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  refine (d1.add d2).congr_deriv ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals (dlog_sub ha hb l0 q1) (dlog_sub ha hb q1 l1), low_refl_log,
    show (1:ℝ)-1/2 = 1/2 by norm_num, show M-1-x+1 = M-x by ring, show M-(M-1-x) = x+1 by ring]
  ring

section
variable {M : ℕ}

theorem Ln_cont : ContinuousOn (Ln M n) (Ioo 0 1) := by
  refine continuousOn_finsetSum _ fun k _ => ContinuousOn.sub ?_ ?_
  · exact fun q hq => (R_deriv hq.1 hq.2).continuousAt.continuousWithinAt
  · intro q hq
    have : ContinuousAt (R M k) (1-q) := (R_deriv (by linarith [hq.2]) (by linarith [hq.1])).continuousAt
    exact (ContinuousAt.comp (f := fun q : ℝ => 1-q) this (by fun_prop)).continuousWithinAt

theorem dL_meas : AEStronglyMeasurable (fun y => dens a b y * Ln M n y) (volume.restrict (Ioc 0 1)) := by
  rw [← restrict_Ioo_eq_restrict_Ioc]
  exact (dens_meas a b).aestronglyMeasurable.mul (Ln_cont.aestronglyMeasurable measurableSet_Ioo)

theorem dL_bound {y : ℝ} (h0 : 0 < y) (h1 : y < 1) : ‖dens a b y * Ln M n y‖ ≤ ‖dlog a b y‖ := by
  have p := dens_pos (a := a) (b := b) h0 h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, dlog, abs_mul, abs_mul, abs_sub_comm (Real.log y)]
  exact mul_le_mul_of_nonneg_left (Ln_bound h0 h1).1 (abs_nonneg _)

theorem dL_int (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable (fun y => dens a b y * Ln M n y) volume 0 1 := by
  refine (dlog_int ha hb).mono_fun (by rw [uIoc_of_le zero_le_one]; exact dL_meas) ?_
  rw [uIoc_of_le zero_le_one]
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae ae_one] with y hy hne
  exact dL_bound hy.1 (lt_of_le_of_ne hy.2 hne)

theorem dL_lim (ha : 0 < a) (hb : 0 < b) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => ∫ y in c..1, dens a b y * Ln M n y) atTop (𝓝 (-∫ y in c..1, dlog a b y)) := by
  rw [← intervalIntegral.integral_neg]
  have sub : uIoc c 1 ⊆ Ioc 0 1 := by rw [uIoc_of_le hc.2]; exact Ioc_subset_Ioc_left hc.1
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun y => ‖dlog a b y‖)
    (.of_forall fun n => (dL_meas (n := n)).mono_measure (Measure.restrict_mono_set _ sub)) (.of_forall fun n => ?_)
    (dlog_sub ha hb hc ⟨zero_le_one,le_rfl⟩).norm ?_
  · filter_upwards [ae_one] with y hne hy
    exact dL_bound (sub hy).1 (lt_of_le_of_ne (sub hy).2 hne)
  · filter_upwards [ae_one] with y hne hy
    have := ((Ln_bound (M := M) (n := 0) (sub hy).1 (lt_of_le_of_ne (sub hy).2 hne)).2).const_mul (dens a b y)
    convert this using 2
    unfold dlog; ring

theorem Kn_int (ha : 0 < a) (hb : 0 < b) (hab : a+b = M+1) (h0 : 0 < q) (h1 : q < 1) :
    (∫ y in q..1, dens a b y * Ln M n y) + Dn n a b * inc q a b = -Kn M n a b q ∧
    (∫ y in (0:ℝ)..1, dens a b y * Ln M n y) + Dn n a b * beta a b = 0 := by
  have l0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have l1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have qI : q ∈ Icc (0:ℝ) 1 := ⟨h0.le,h1.le⟩
  have i1 := dL_int (M := M) (n := n) ha hb
  have i1q : IntervalIntegrable (fun y => dens a b y * Ln M n y) volume q 1 :=
    i1.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le zero_le_one]) (by rwa [uIcc_of_le zero_le_one]))
  obtain ⟨e0,e1⟩ := Kn_ends (M := M) (n := n) ha hb hab
  have sp : ∀ y, dens a b y * (Ln M n y + Dn n a b) = dens a b y * Ln M n y + Dn n a b * dens a b y := fun y => by ring
  constructor
  · have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (a := q) (b := 1) (f := Kn M n a b)
      (f' := fun y => dens a b y * (Ln M n y + Dn n a b)) h1 (fun y hy => Kn_deriv (h0.trans hy.1) hy.2 ha hb hab)
      (by simp only [sp]; exact i1q.add ((sub_int ha hb qI l1).const_mul _))
      ((Kn_deriv h0 h1 ha hb hab).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) e1
    simp only [sp] at this
    rw [intervalIntegral.integral_add i1q ((sub_int ha hb qI l1).const_mul _), intervalIntegral.integral_const_mul, zero_sub] at this
    exact this
  · have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (a := 0) (b := 1) (f := Kn M n a b)
      (f' := fun y => dens a b y * (Ln M n y + Dn n a b)) zero_lt_one (fun y hy => Kn_deriv hy.1 hy.2 ha hb hab)
      (by simp only [sp]; exact i1.add ((dens_int ha hb).const_mul _)) e0 e1
    simp only [sp] at this
    rwa [intervalIntegral.integral_add i1 ((dens_int ha hb).const_mul _), intervalIntegral.integral_const_mul, sub_zero,
      full ha hb] at this

theorem Kn_lim {x : ℝ} (hq : 0 < q) (hq1 : q < 1) (h0 : -1 < x) (hx : x < M) :
    Tendsto (fun n => Kn M n (x+1) (M-x) q) atTop (𝓝 (deriv (cdf q M) x * beta (x+1) (M-x))) := by
  have ha : 0 < x+1 := by linarith
  have hb : 0 < (M:ℝ)-x := by linarith
  have B0 := beta_pos ha hb
  have d := ((inc_par hq hq1 hx).fun_div (beta_par h0 hx) B0.ne').deriv
  have e : deriv (cdf q M) x = _ := d
  rw [e]
  have k (n) := Kn_int (n := n) ha hb (show x+1+((M:ℝ)-x) = M+1 by ring) hq hq1
  have eK : ∀ n, Kn M n (x+1) (M-x) q = -(∫ y in q..1, dens (x+1) (M-x) y * Ln M n y) +
      (∫ y in (0:ℝ)..1, dens (x+1) (M-x) y * Ln M n y) * (inc q (x+1) (M-x) / beta (x+1) (M-x)) := fun n => by
    obtain ⟨k1,k2⟩ := k n
    have : Dn n (x+1) (M-x) = -(∫ y in (0:ℝ)..1, dens (x+1) (M-x) y * Ln M n y) / beta (x+1) (M-x) := by
      rw [eq_div_iff B0.ne']; linarith
    rw [this] at k1
    linear_combination k1
  simp only [eK]
  have := (dL_lim (M := M) ha hb ⟨hq.le,hq1.le⟩).neg.add ((dL_lim (M := M) ha hb ⟨le_rfl,zero_le_one⟩).mul_const
    (inc q (x+1) (M-x) / beta (x+1) (M-x)))
  convert this using 2
  have := B0.ne'
  field_simp
  ring
end
end
end Corner.Cube
