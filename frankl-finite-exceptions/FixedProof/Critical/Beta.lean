module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! The incomplete beta integral `∫ y in c..1, y^(a-1) (1-y)^(b-1)`: integrability, the complete
integral, a scaled version, and two identities by parts. -/
open MeasureTheory Set ProbabilityTheory
namespace Critical
noncomputable section
variable {a b c : ℝ}

def dens (a b y : ℝ) : ℝ := y^(a-1) * (1-y)^(b-1)
/-- The upper incomplete beta integral. -/
def inc (c a b : ℝ) : ℝ := ∫ y in c..1, dens a b y

theorem dens_pos {y : ℝ} (h0 : 0 < y) (h1 : y < 1) : 0 < dens a b y :=
  mul_pos (Real.rpow_pos_of_pos h0 _) (Real.rpow_pos_of_pos (sub_pos.mpr h1) _)

@[fun_prop] theorem dens_meas (a b : ℝ) : Measurable (dens a b) := by unfold dens; fun_prop

theorem dens_cont : ContinuousOn (dens a b) (Ioo 0 1) := fun y hy => by
  refine ContinuousAt.continuousWithinAt ?_
  unfold dens
  exact (Real.continuousAt_rpow_const _ _ (.inl hy.1.ne')).mul
    ((continuousAt_const.sub continuousAt_id).rpow_const (.inl (sub_pos.mpr hy.2).ne'))

theorem dens_cast (a b : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (x:ℂ)^((a:ℂ)-1) * (1-(x:ℂ))^((b:ℂ)-1) = ((dens a b x : ℝ) : ℂ) := by
  unfold dens
  push_cast [Complex.ofReal_cpow hx.1, Complex.ofReal_cpow (sub_nonneg.mpr hx.2)]
  rfl

theorem dens_int (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable (dens a b) volume 0 1 := by
  have h := Complex.betaIntegral_convergent (u := a) (v := b) (by simpa) (by simpa)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one] at h ⊢
  refine (h.re).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [dens_cast a b hx]; simp

theorem full (ha : 0 < a) (hb : 0 < b) : ∫ y in (0:ℝ)..1, dens a b y = beta a b := by
  have h : Complex.betaIntegral a b = ((∫ y in (0:ℝ)..1, dens a b y : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    exact dens_cast a b hx
  rw [beta_eq_betaIntegralReal a b ha hb, h, Complex.ofReal_re]

theorem sub_int (ha : 0 < a) (hb : 0 < b) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (dens a b) volume x y :=
  (dens_int ha hb).mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le zero_le_one])
    (by rwa [uIcc_of_le zero_le_one]))

/-- For `c > 0` the first exponent can be anything. -/
theorem upper_int (hc : 0 < c) (hc1 : c ≤ 1) (hb : 0 < b) : IntervalIntegrable (dens a b) volume c 1 := by
  have h := sub_int (a := 1) one_pos hb ⟨hc.le,hc1⟩ (right_mem_Icc.mpr zero_le_one)
  have e : dens a b = fun y => y^(a-1) * dens 1 b y := by
    funext y; simp [dens]
  rw [e]
  refine h.continuousOn_mul fun y hy => ?_
  rw [uIcc_of_le hc1] at hy
  exact (Real.continuousAt_rpow_const _ _ (.inl (hc.trans_le hy.1).ne')).continuousWithinAt

theorem inc_pos (hc : 0 < c) (hc1 : c < 1) (hb : 0 < b) : 0 < inc c a b :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (upper_int hc hc1.le hb)
    (fun _ hy => dens_pos (hc.trans hy.1) hy.2) hc1

theorem inc_add (hc : 0 < c) (hc1 : c ≤ 1) (hb : 0 < b) :
    inc c (a+1) b + inc c a (b+1) = inc c a b := by
  unfold inc
  rw [← intervalIntegral.integral_add (upper_int hc hc1 hb) (upper_int hc hc1 (by linarith))]
  refine intervalIntegral.integral_congr_ae ?_
  have : ∀ᵐ y : ℝ, y ≠ 1 := by simp [ae_iff]
  filter_upwards [this] with y hne hy
  rw [uIoc_of_le hc1] at hy
  have h0 : 0 < y := hc.trans hy.1
  have h1 : 0 < 1-y := sub_pos.mpr (lt_of_le_of_ne hy.2 hne)
  unfold dens
  rw [show a+1-1 = a-1+1 by ring, show b+1-1 = b-1+1 by ring, Real.rpow_add_one h0.ne', Real.rpow_add_one h1.ne']
  ring

theorem parts (hc : 0 < c) (hc1 : c ≤ 1) (hb : 0 < b) :
    (a+b) * inc c (a+1) b = a * inc c a b + c^a * (1-c)^b := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun y : ℝ => y^a * (1-y)^b) (f' := fun y => a * dens a b y - (a+b) * dens (a+1) b y) hc1 ?_ ?_ ?_
  · rw [intervalIntegral.integral_sub ((upper_int hc hc1 hb).const_mul _) ((upper_int hc hc1 hb).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
    simp only [sub_self, Real.zero_rpow hb.ne', mul_zero, zero_sub] at h
    unfold inc; linarith
  · intro y hy
    exact ((Real.continuousAt_rpow_const _ _ (.inl (hc.trans_le hy.1).ne')).mul
      ((continuousAt_const.sub continuousAt_id).rpow_const (.inr hb.le))).continuousWithinAt
  · intro y hy
    have h0 : 0 < y := hc.trans hy.1
    have h1 : 0 < 1-y := sub_pos.mpr hy.2
    have d := (Real.hasDerivAt_rpow_const (p := a) (.inl h0.ne')).mul
      (((hasDerivAt_id y).const_sub 1).rpow_const (p := b) (.inl h1.ne'))
    refine d.congr_deriv ?_
    simp only [dens, id]
    have e1 : (1-y)^b = (1-y)^(b-1) * (1-y) := by rw [← Real.rpow_add_one h1.ne']; ring_nf
    have e2 : y^(a+1-1) = y^(a-1) * y := by rw [← Real.rpow_add_one h0.ne']; ring_nf
    have e3 : y^a = y^(a-1) * y := by rw [← Real.rpow_add_one h0.ne']; ring_nf
    rw [e1,e2,e3]; ring
  · exact ((upper_int hc hc1 hb).const_mul _).sub ((upper_int hc hc1 hb).const_mul _)

/-- The integral over `[0, c]` with total exponent. -/
theorem scaled {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (hc : 0 < c) :
    IntervalIntegrable (fun x => x^(s-1) * (c-x)^(u-1)) volume 0 c ∧
    ∫ x in (0:ℝ)..c, x^(s-1) * (c-x)^(u-1) = c^(s+u-1) * beta s u := by
  have e : ∀ x ∈ Ioc (0:ℝ) c, x^(s-1) * (c-x)^(u-1) = c^(s+u-2) * dens s u (c⁻¹*x) := by
    intro x hx
    have h1 : 0 ≤ 1 - c⁻¹*x := by
      rw [sub_nonneg, inv_mul_le_iff₀ hc, mul_one]; exact hx.2
    have h2 : c-x = c*(1-c⁻¹*x) := by field_simp
    have h3 : x = c*(c⁻¹*x) := by field_simp
    unfold dens
    rw [h2, Real.mul_rpow hc.le h1]
    conv_lhs => rw [h3, Real.mul_rpow hc.le (by have := hx.1; positivity)]
    rw [← mul_inv_cancel_left₀ hc.ne' x, inv_mul_cancel_left₀ hc.ne', mul_inv_cancel_left₀ hc.ne',
      show s+u-2 = (s-1)+(u-1) by ring, Real.rpow_add hc]
    ring
  have hi : IntervalIntegrable (fun x => c^(s+u-2) * dens s u (c⁻¹*x)) volume 0 c := by
    have := (dens_int hs hu).comp_mul_left (c := c⁻¹)
    simp only [zero_div, one_div, inv_inv] at this
    exact this.const_mul _
  refine ⟨hi.congr fun x hx => (e x ?_).symm, ?_⟩
  · rwa [uIoc_of_le hc.le] at hx
  · rw [intervalIntegral.integral_congr_ae (g := fun x => c^(s+u-2) * dens s u (c⁻¹*x))
      (.of_forall fun x hx => e x (by rwa [uIoc_of_le hc.le] at hx)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left _ (inv_ne_zero hc.ne'), mul_zero, inv_mul_cancel₀ hc.ne', full hs hu,
      smul_eq_mul, inv_inv, ← mul_assoc, ← Real.rpow_add_one hc.ne']
    ring_nf

end
end Critical
