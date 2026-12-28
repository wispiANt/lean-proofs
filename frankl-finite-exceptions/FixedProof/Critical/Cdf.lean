module

public import FixedProof.Critical.Beta
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

@[expose] public section

/-! The function `cdf q M x = Pr(Beta(x+1, M-x) ≥ q)` for real `x`: Pascal's rule and the derivative in `x`. -/
open MeasureTheory Set ProbabilityTheory Filter
open scoped Topology
namespace Critical
noncomputable section
variable {a b q : ℝ}

def reg (q a b : ℝ) : ℝ := inc q a b / beta a b
/-- `Pr(Beta(x+1, M-x) ≥ q)` for `-1 < x < M`. -/
def cdf (q M x : ℝ) : ℝ := reg q (x+1) (M-x)

theorem beta_left (ha : 0 < a) (hb : 0 < b) : (a+b) * beta (a+1) b = a * beta a b := by
  have := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  unfold beta
  rw [show a+1+b = a+b+1 by ring, Real.Gamma_add_one ha.ne', Real.Gamma_add_one (add_pos ha hb).ne']
  field_simp

theorem beta_comm' (a b : ℝ) : beta a b = beta b a := by
  unfold beta; rw [mul_comm, add_comm]

theorem beta_right (ha : 0 < a) (hb : 0 < b) : (a+b) * beta a (b+1) = b * beta a b := by
  rw [beta_comm' a, beta_comm' a, add_comm a b]; exact beta_left hb ha

theorem reg_pascal (hq : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hb : 0 < b) :
    reg q (a+1) (b+1) = (1-q) * reg q (a+1) b + q * reg q a (b+1) := by
  have h1 := parts (a := a) hq hq1.le hb
  have h2 := inc_add (a := a) hq hq1.le hb
  have h3 := parts (a := a+1) hq hq1.le hb
  have h4 := inc_add (a := a+1) hq hq1.le hb
  have hB := beta_pos ha hb
  have b1 := beta_left ha hb
  have b2 := beta_right ha hb
  have b3 := beta_right (a := a+1) (by linarith) hb
  have hs : 0 < a+b := by linarith
  have hs1 : 0 < a+1+b := by linarith
  have e1 : beta (a+1) b = a/(a+b) * beta a b := by field_simp; linarith
  have e2 : beta a (b+1) = b/(a+b) * beta a b := by field_simp; linarith
  have e3 : beta (a+1) (b+1) = b/(a+1+b) * (a/(a+b) * beta a b) := by rw [← e1]; field_simp; linarith
  rw [Real.rpow_add_one hq.ne'] at h3
  have i1 : a * inc q a (b+1) = b * inc q (a+1) b - q^a*(1-q)^b := by linear_combination a*h2 - h1
  have i2 : (a+1+b) * inc q (a+1) (b+1) = b * inc q (a+1) b - q^a*q*(1-q)^b := by
    linear_combination (a+1+b)*h4 - h3
  have i1' : inc q a (b+1) = (b * inc q (a+1) b - q^a*(1-q)^b)/a := by field_simp; linarith
  have i2' : inc q (a+1) (b+1) = (b * inc q (a+1) b - q^a*q*(1-q)^b)/(a+1+b) := by field_simp; linarith
  unfold reg
  rw [e1,e2,e3,i1',i2']
  field_simp
  ring

/-- **Pascal's rule for real arguments.** -/
theorem cdf_pascal (hq : 0 < q) (hq1 : q < 1) {M x : ℝ} (h0 : 0 < x) (h1 : x < M) :
    cdf q (M+1) x = (1-q) * cdf q M x + q * cdf q M (x-1) := by
  unfold cdf
  rw [show M+1-x = M-x+1 by ring, show M-(x-1) = M-x+1 by ring, show x-1+1 = x by ring]
  exact reg_pascal hq hq1 h0 (sub_pos.mpr h1)

theorem cdf_zero (hq1 : q < 1) {M : ℝ} (hM : 0 < M) : cdf q M 0 = (1-q)^M := by
  have h : inc q 1 M = (1-q)^M / M := by
    unfold inc dens
    simp only [sub_self, Real.rpow_zero, one_mul]
    rw [intervalIntegral.integral_comp_sub_left (fun x => x^(M-1)), integral_rpow (.inl (by linarith))]
    simp [Real.zero_rpow hM.ne']
  have hb : beta 1 M = 1/M := by
    unfold beta
    rw [add_comm, Real.Gamma_add_one hM.ne', Real.Gamma_one]
    have := (Real.Gamma_pos_of_pos hM).ne'
    field_simp
  unfold cdf reg
  rw [zero_add, sub_zero, h, hb]; field_simp

theorem inc_diff (hq : 0 < q) (hq1 : q < 1) {M x : ℝ} (hx : x < M) :
    DifferentiableAt ℝ (fun x => inc q (x+1) (M-x)) x := by
  set b := M-x with hb
  have hb0 : 0 < b := sub_pos.mpr hx
  set A := |x|+b with hA
  let K := q^(-A)
  have hlog : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq hq1)
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := q) (b := 1)
    (F := fun z y => dens (z+1) (M-z) y) (F' := fun z y => dens (z+1) (M-z) y * (Real.log y - Real.log (1-y)))
    (x₀ := x) (s := Metric.ball x (b/2)) (bound := fun y => K*(-Real.log q)*dens 1 (b/2) y + K*(4/b)*dens 1 (b/4) y)
    (Metric.ball_mem_nhds _ (by positivity)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact h.2.differentiableAt
  · exact .of_forall fun z => (dens_meas _ _).aestronglyMeasurable
  · exact upper_int hq hq1.le hb0
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · have : ∀ᵐ y : ℝ, y ≠ 1 := by simp [ae_iff]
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
  · have : ∀ᵐ y : ℝ, y ≠ 1 := by simp [ae_iff]
    filter_upwards [this] with y hne hy z _
    rw [uIoc_of_le hq1.le] at hy
    have h0 : 0 < y := hq.trans hy.1
    have h1 : 0 < 1-y := sub_pos.mpr (lt_of_le_of_ne hy.2 hne)
    have d1 := ((((hasDerivAt_id z).add_const 1).sub_const 1).const_rpow h0)
    have d2 := (((((hasDerivAt_id z).const_sub M).sub_const 1)).const_rpow h1)
    refine (d1.mul d2).congr_deriv ?_
    simp only [dens, id]; ring

theorem beta_diff {M x : ℝ} (h0 : -1 < x) (hx : x < M) :
    DifferentiableAt ℝ (fun x => beta (x+1) (M-x)) x := by
  have e : (fun x => beta (x+1) (M-x)) = fun x => Real.Gamma (x+1) * Real.Gamma (M-x) / Real.Gamma (M+1) := by
    funext x; unfold beta; congr 2; ring
  rw [e]
  have d {y : ℝ} (hy : 0 < y) : DifferentiableAt ℝ Real.Gamma y :=
    Real.differentiableAt_Gamma fun m => by have : (0:ℝ) ≤ m := m.cast_nonneg; linarith
  refine DifferentiableAt.div_const (DifferentiableAt.mul ?_ ?_) _
  · exact DifferentiableAt.comp (g := Real.Gamma) (f := fun x => x+1) x (d (by linarith)) (by fun_prop)
  · exact DifferentiableAt.comp (g := Real.Gamma) (f := fun x => M-x) x (d (by linarith)) (by fun_prop)

theorem cdf_diff (hq : 0 < q) (hq1 : q < 1) {M x : ℝ} (h0 : -1 < x) (hx : x < M) :
    DifferentiableAt ℝ (cdf q M) x :=
  (inc_diff hq hq1 hx).div (beta_diff h0 hx) (beta_pos (by linarith) (by linarith)).ne'

theorem cdf_pos (hq : 0 < q) (hq1 : q < 1) {M x : ℝ} (h0 : -1 < x) (hx : x < M) : 0 < cdf q M x :=
  div_pos (inc_pos hq hq1 (by linarith)) (beta_pos (by linarith) (by linarith))

theorem cdf_lt_one (hq : 0 < q) (hq1 : q < 1) {M x : ℝ} (h0 : -1 < x) (hx : x < M) : cdf q M x < 1 := by
  have ha : 0 < x+1 := by linarith
  have hb : 0 < M-x := by linarith
  unfold cdf reg
  rw [div_lt_one (beta_pos ha hb), ← full ha hb, ← intervalIntegral.integral_add_adjacent_intervals
    (sub_int ha hb ⟨le_rfl,zero_le_one⟩ ⟨hq.le,hq1.le⟩) (upper_int hq hq1.le hb)]
  have := intervalIntegral.intervalIntegral_pos_of_pos_on (sub_int (a := x+1) (b := M-x) ha hb ⟨le_rfl,zero_le_one⟩ ⟨hq.le,hq1.le⟩)
    (fun _ hy => dens_pos hy.1 (hy.2.trans hq1)) hq
  unfold inc; linarith
end
end Critical
