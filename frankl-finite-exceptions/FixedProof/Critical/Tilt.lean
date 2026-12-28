module

public import FixedProof.Critical.Cdf
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! Exponential tilts of the incomplete beta integral: a covariance inequality on `[c, 1]` and the
monotonicity in `c` of the sum of the two opposite tilts. -/
open MeasureTheory Set ProbabilityTheory
namespace Critical
noncomputable section
variable {a b c h y : ℝ}

/-- The tilt `(y/(1-y))^h`. -/
def om (h y : ℝ) : ℝ := y^h * (1-y)^(-h)

theorem om_pos (h0 : 0 < y) (h1 : y < 1) : 0 < om h y :=
  mul_pos (Real.rpow_pos_of_pos h0 _) (Real.rpow_pos_of_pos (sub_pos.mpr h1) _)

theorem om_mono (hh : 0 ≤ h) {z : ℝ} (h0 : 0 < y) (hyz : y ≤ z) (h1 : z < 1) : om h y ≤ om h z := by
  have : 0 < 1-z := by linarith
  have := Real.rpow_le_rpow_of_nonpos this (show 1-z ≤ 1-y by linarith) (neg_nonpos.mpr hh)
  have := Real.rpow_le_rpow h0.le hyz hh
  unfold om
  exact mul_le_mul ‹y^h ≤ z^h› ‹(1-y)^(-h) ≤ (1-z)^(-h)› (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (h0.le.trans hyz) _)

theorem om_strict (hh : 0 < h) {z : ℝ} (h0 : 0 < y) (hyz : y < z) (h1 : z < 1) : om h y < om h z := by
  have e1 := Real.rpow_le_rpow_of_nonpos (show 0 < 1-z by linarith) (show 1-z ≤ 1-y by linarith) (neg_nonpos.mpr hh.le)
  have e2 := Real.rpow_lt_rpow h0.le hyz hh
  have := Real.rpow_pos_of_pos h0 h
  have := Real.rpow_pos_of_pos (show 0 < 1-y by linarith) (-h)
  unfold om
  exact mul_lt_mul e2 e1 this (Real.rpow_nonneg (h0.le.trans hyz.le) _)

theorem dens_up (h0 : 0 < y) (h1 : y < 1) : dens (a+h) (b-h) y = dens a b y * om h y := by
  have hy : 0 < 1-y := by linarith
  unfold dens om
  rw [show a+h-1 = a-1+h by ring, show b-h-1 = b-1+-h by ring, Real.rpow_add h0, Real.rpow_add hy]; ring

theorem dens_down (h0 : 0 < y) (h1 : y < 1) : dens (a-h) (b+h) y = dens a b y / om h y := by
  have hy : 0 < 1-y := by linarith
  have p1 := Real.rpow_pos_of_pos h0 h
  have p2 := Real.rpow_pos_of_pos hy h
  unfold dens om
  rw [show a-h-1 = a-1+-h by ring, show b+h-1 = b-1+h by ring, Real.rpow_add h0, Real.rpow_add hy,
    Real.rpow_neg h0.le, Real.rpow_neg hy.le]
  field_simp

theorem dens_succ (h0 : 0 < y) : dens (a+1) b y = dens a b y * y := by
  unfold dens
  rw [add_sub_cancel_right, show y^a = y^(a-1)*y by rw [← Real.rpow_add_one h0.ne']; ring_nf]; ring

theorem inc_deriv (h0 : 0 < c) (h1 : c < 1) (hb : 0 < b) :
    HasDerivAt (fun c => inc c a b) (-dens a b c) c :=
  intervalIntegral.integral_hasDerivAt_left (upper_int h0 h1.le hb)
    ((dens_meas a b).stronglyMeasurable.stronglyMeasurableAtFilter)
    (dens_cont.continuousAt (Ioo_mem_nhds h0 h1))

theorem om_deriv (h0 : 0 < y) (h1 : y < 1) : HasDerivAt (om h) (h * om h y / (y*(1-y))) y := by
  have hy : 0 < 1-y := by linarith
  have d := (Real.hasDerivAt_rpow_const (p := h) (.inl h0.ne')).mul
    (((hasDerivAt_id y).const_sub 1).rpow_const (p := -h) (.inl hy.ne'))
  refine d.congr_deriv ?_
  simp only [id, om]
  rw [Real.rpow_sub_one h0.ne', Real.rpow_sub_one hy.ne']
  field_simp; ring

/-- `t + 1/t` for the relative tilt increases on `[c, 1)`. -/
theorem pair_mono (hh : 0 < h) (hc : 0 < c) {z : ℝ} (h0 : c ≤ y) (hyz : y < z) (h1 : z < 1) :
    om h y/om h c + om h c/om h y < om h z/om h c + om h c/om h z := by
  have pc : 0 < om h c := om_pos hc (by linarith)
  have py : 0 < om h y := om_pos (by linarith) (by linarith)
  have pz : 0 < om h z := om_pos (by linarith) h1
  have m1 := om_mono hh.le hc h0 (by linarith)
  have m2 := om_strict hh (by linarith) hyz h1
  have : om h z/om h c + om h c/om h z - (om h y/om h c + om h c/om h y) =
      (om h z - om h y)*(om h y*om h z - om h c^2)/(om h c*om h y*om h z) := by field_simp; ring
  have : 0 < (om h z - om h y)*(om h y*om h z - om h c^2)/(om h c*om h y*om h z) := by
    refine div_pos (mul_pos (by linarith) ?_) (by positivity)
    nlinarith
  linarith

/-- Covariance of `y` and the two tilts on `[c, 1]`, after integration by parts. -/
theorem cheb (ha : 0 < a) (hh : 0 < h) (hb : 0 < b-h) (h0 : 0 < c) (h1 : c < 1) :
    c^a*(1-c)^b * (inc c (a+h) (b-h)/om h c + om h c*inc c (a-h) (b+h)) <
      inc c a b * (h*(inc c (a+h) (b-h)/om h c - om h c*inc c (a-h) (b+h)) + 2*(c^a*(1-c)^b)) := by
  have hb0 : 0 < b := by linarith
  have hb2 : 0 < b+h := by linarith
  set w := om h c with hw
  have w0 : 0 < w := om_pos h0 h1
  have I0 := inc_pos (a := a) h0 h1 hb0
  set m := inc c (a+1) b / inc c a b with hm
  have m1 : m < 1 := by
    rw [hm, div_lt_one I0, ← inc_add (a := a) h0 h1.le hb0]
    linarith [inc_pos (a := a) h0 h1 (show 0 < b+1 by linarith)]
  have u {a' b' : ℝ} (hb' : 0 < b') := upper_int (a := a') h0 h1.le hb'
  have mc : c ≤ m := by
    rw [hm, le_div_iff₀ I0]
    unfold inc
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo h1.le ((u hb0).const_mul _) (u hb0) fun y hy => ?_
    rw [dens_succ (h0.trans hy.1), mul_comm]
    exact mul_le_mul_of_nonneg_left hy.1.le (dens_pos (h0.trans hy.1) hy.2).le
  let C : ℝ → ℝ := fun y => om h y/w + w/om h y
  let E : ℝ → ℝ := fun y => (1/w*dens (a+1+h) (b-h) y + w*dens (a+1-h) (b+h) y - C m*dens (a+1) b y)
    - m*(1/w*dens (a+h) (b-h) y + w*dens (a-h) (b+h) y - C m*dens a b y)
  have Ee {y : ℝ} (hy : c ≤ y) (hy1 : y < 1) : E y = dens a b y*((y-m)*(C y - C m)) := by
    have y0 := h0.trans_le hy
    have := (om_pos (h := h) y0 hy1).ne'
    simp only [E, C]
    rw [dens_up y0 hy1, dens_down y0 hy1, dens_up y0 hy1, dens_down y0 hy1, dens_succ y0]
    field_simp
  have i1 := ((((u (a' := a+1+h) hb).const_mul (1/w)).add ((u (a' := a+1-h) hb2).const_mul w)).sub ((u (a' := a+1) hb0).const_mul (C m)))
  have i2 := ((((u (a' := a+h) hb).const_mul (1/w)).add ((u (a' := a-h) hb2).const_mul w)).sub ((u (a' := a) hb0).const_mul (C m)))
  have iE : IntervalIntegrable E volume c 1 := i1.sub (i2.const_mul m)
  have mem : m ∈ uIcc c 1 := by rw [uIcc_of_le h1.le]; exact ⟨mc,m1.le⟩
  have pos : 0 < ∫ y in c..1, E y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (iE.mono_set (uIcc_subset_uIcc_left mem))
      (iE.mono_set (uIcc_subset_uIcc_right mem))]
    refine add_pos_of_nonneg_of_pos ?_ ?_
    · refine intervalIntegral.integral_nonneg mc fun y hy => ?_
      have y1 := hy.2.trans_lt m1
      rw [Ee hy.1 y1]
      rcases hy.2.eq_or_lt with rfl | hlt
      · simp
      refine mul_nonneg (dens_pos (h0.trans_le hy.1) y1).le (mul_nonneg_of_nonpos_of_nonpos (by linarith) ?_)
      have := pair_mono hh h0 hy.1 hlt m1
      simp only [C]; linarith
    · refine intervalIntegral.intervalIntegral_pos_of_pos_on (iE.mono_set (uIcc_subset_uIcc_right mem)) (fun y hy => ?_) m1
      have y1 := mc.trans_lt hy.1
      rw [Ee y1.le hy.2]
      refine mul_pos (dens_pos (h0.trans y1) hy.2) (mul_pos (by linarith [hy.1]) ?_)
      have := pair_mono hh h0 mc hy.1 hy.2
      simp only [C]; linarith
  have val : ∫ y in c..1, E y = (1/w*inc c (a+1+h) (b-h) + w*inc c (a+1-h) (b+h))
      - m*(1/w*inc c (a+h) (b-h) + w*inc c (a-h) (b+h)) := by
    simp only [E]
    rw [intervalIntegral.integral_sub i1 (i2.const_mul m), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (((u hb).const_mul _).add ((u hb2).const_mul _)) ((u hb0).const_mul _),
      intervalIntegral.integral_add ((u hb).const_mul _) ((u hb2).const_mul _),
      intervalIntegral.integral_sub (((u hb).const_mul _).add ((u hb2).const_mul _)) ((u hb0).const_mul _),
      intervalIntegral.integral_add ((u hb).const_mul _) ((u hb2).const_mul _)]
    simp only [intervalIntegral.integral_const_mul]
    change (1/w*inc c (a+1+h) (b-h) + w*inc c (a+1-h) (b+h) - C m*inc c (a+1) b)
      - m*(1/w*inc c (a+h) (b-h) + w*inc c (a-h) (b+h) - C m*inc c a b) = _
    have : inc c (a+1) b = m*inc c a b := by rw [hm]; field_simp
    rw [this]; ring
  rw [val] at pos
  have p0 := parts (a := a) h0 h1.le hb0
  have p1 := parts (a := a+h) h0 h1.le hb
  have p2 := parts (a := a-h) h0 h1.le hb2
  have hc1 : 0 < 1-c := by linarith
  have q1 : c^(a+h)*(1-c)^(b-h) = c^a*(1-c)^b*w := by
    rw [hw, om, Real.rpow_add h0, show b-h = b+-h by ring, Real.rpow_add hc1]; ring
  have q2 : c^(a-h)*(1-c)^(b+h) = c^a*(1-c)^b/w := by
    have r1 := Real.rpow_pos_of_pos h0 h
    have r2 := Real.rpow_pos_of_pos hc1 h
    rw [hw, om, show a-h = a+-h by ring, Real.rpow_add h0, Real.rpow_add hc1, Real.rpow_neg h0.le, Real.rpow_neg hc1.le]
    field_simp
  rw [q1, show a+h+(b-h) = a+b by ring, show a+h+1 = a+1+h by ring] at p1
  rw [q2, show a-h+(b+h) = a+b by ring, show a-h+1 = a+1-h by ring] at p2
  set G := c^a*(1-c)^b with hG
  have em : m*inc c a b = inc c (a+1) b := by rw [hm]; field_simp
  set X := inc c (a+h) (b-h)
  set Y := inc c (a-h) (b+h)
  set X1 := inc c (a+1+h) (b-h)
  set Y1 := inc c (a+1-h) (b+h)
  set V := inc c a b
  have hN : 0 < a+b := by linarith
  have k := mul_pos (mul_pos hN I0) pos
  have e : (a+b)*V*((1/w*X1 + w*Y1) - m*(1/w*X + w*Y)) =
      V*(1/w*((a+b)*X1) + w*((a+b)*Y1)) - ((a+b)*(m*V))*(1/w*X + w*Y) := by ring
  rw [e, em, p0, p1, p2] at k
  have e2 : V*(1/w*((a+h)*X + G*w) + w*((a-h)*Y + G/w)) - (a*V+G)*(1/w*X + w*Y) =
      V*(h*(X/w - w*Y) + 2*G) - G*(X/w + w*Y) := by field_simp; ring
  linarith
end
end Critical
