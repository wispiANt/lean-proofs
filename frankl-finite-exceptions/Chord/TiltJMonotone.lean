module

public import Chord.TiltJIntegrable
public import Chord.TiltIntegralOrigin
public import Chord.TiltPower
public import Chord.TiltIntegralVarianceGap
public import Chord.RatioKernelChange

@[expose] public section

/-! Monotonicity of the half-line J integrals in the kernel parameter,
variance and exponential rate. -/

open MeasureTheory Filter Set
open scoped Topology

namespace Chord

private theorem halfKernel_nonneg_all (a s : ℝ) : 0 ≤ halfKernel a s := by
  rcases le_total 0 s with h | h
  · exact halfKernel_nonneg a h
  · unfold halfKernel
    rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg h
    intro t ht
    apply neg_nonneg.mpr
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (Real.one_le_exp_iff.mpr (neg_nonneg.mpr ht.2)))

private theorem halfKernel_mono_parameter {a b t : ℝ} (hab : a ≤ b) (ht : 0 ≤ t) :
    halfKernel a t ≤ halfKernel b t := by
  unfold halfKernel
  have h₁ : Continuous (fun r : ℝ => Real.exp (a*r)*(1-Real.exp (-r))) := by fun_prop
  have h₂ : Continuous (fun r : ℝ => Real.exp (b*r)*(1-Real.exp (-r))) := by fun_prop
  apply intervalIntegral.integral_mono_on ht (h₁.intervalIntegrable 0 t) (h₂.intervalIntegrable 0 t)
  intro r hr
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hr.1))
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr.1)))

private theorem hasDerivAt_halfKernel (a t : ℝ) :
    HasDerivAt (halfKernel a) (Real.exp (a*t)*(1-Real.exp (-t))) t := by
  have h : Continuous (fun r : ℝ => Real.exp (a*r)*(1-Real.exp (-r))) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

noncomputable def halfJ (d : ℕ) (a q v : ℝ) : ℝ :=
  ∫ t in Ioi 0, v*Real.exp ((a+q-1)*t)/(1+v*halfKernel a t)^(d+1)

private theorem halfJ_compare_kernel_variance {d : ℕ} (hd : d ≠ 0) {a b q v w : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hq : q ≤ 1) (hv : 0 < v) (hvw : v ≤ w)
    (hAi : a+q-1 < ((d+1 : ℕ) : ℝ)*a) (hBi : b+q-1 < ((d+1 : ℕ) : ℝ)*b) :
    halfJ d a q v ≤ halfJ d b q w ∧ (v < w → halfJ d a q v < halfJ d b q w) := by
  let D := (d : ℝ)
  let M (a v t : ℝ) := 1+v*halfKernel a t
  let N (a v t : ℝ) := powerDeficit d (M a v) t
  let N' (a v t : ℝ) := D*(v*Real.exp (a*t)*(1-Real.exp (-t)))/(M a v t)^(d+1)
  let W (a v t : ℝ) := v*Real.exp ((a+q-1)*t)/(M a v t)^(d+1)
  have hw : 0 < w := hv.trans_le hvw
  have hM (a v t : ℝ) (hv : 0 ≤ v) : 0 < M a v t := by
    have h := halfKernel_nonneg_all a t
    dsimp [M]
    positivity
  have hN (a v : ℝ) (hv : 0 ≤ v) (t : ℝ) : HasDerivAt (N a v) (N' a v t) t := by
    have h := ((hasDerivAt_halfKernel a t).const_mul v).const_add 1
    have hh : HasDerivAt (M a v) (v*(Real.exp (a*t)*(1-Real.exp (-t)))) t := h
    simpa only [N,N',D,mul_assoc] using hasDerivAt_powerDeficit (d := d) hh (hM a v t hv)
  have hc (a v : ℝ) (hv : 0 ≤ v) : Continuous (N' a v) := by
    have h : Continuous (M a v) :=
      continuous_iff_continuousAt.mpr fun t =>
        (((hasDerivAt_halfKernel a t).const_mul v).const_add 1).continuousAt
    exact (by fun_prop : Continuous (fun t : ℝ => D*(v*Real.exp (a*t)*(1-Real.exp (-t))))).div
      (h.pow (d+1)) (fun t => pow_ne_zero _ (hM a v t hv).ne')
  have hW (a v : ℝ) (hv : 0 ≤ v) : Continuous (fun t => D*W a v t) := by
    have h : Continuous (M a v) :=
      continuous_iff_continuousAt.mpr fun t =>
        (((hasDerivAt_halfKernel a t).const_mul v).const_add 1).continuousAt
    exact continuous_const.mul ((by fun_prop : Continuous (fun t : ℝ => v*Real.exp ((a+q-1)*t))).div
      (h.pow (d+1)) (fun t => pow_ne_zero (d+1) (hM a v t hv).ne'))
  have hEq (a v t : ℝ) (ht : 0 < t) : D*W a v t = tiltWeight q t*N' a v t := by
    have he : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    have ht' : Real.exp t-1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)).ne'
    dsimp [W,N',tiltWeight]
    rw [Real.exp_neg, show (a+q-1)*t = q*t+a*t-t by ring, Real.exp_sub, Real.exp_add]
    field_simp
  have hle (t : ℝ) (ht : 0 ≤ t) : N a v t ≤ N b w t := by
    have h := mul_le_mul hvw (halfKernel_mono_parameter hab ht)
      (halfKernel_nonneg_all a t) hw.le
    have hh : M a v t ≤ M b w t := add_le_add_right h 1
    have hh' := inv_anti₀ (pow_pos (hM a v t hv.le) d)
      (pow_le_pow_left₀ (hM a v t hv.le).le hh d)
    exact sub_le_sub_left hh' 1
  have hzero (a v : ℝ) : N a v 0 = 0 := by simp [N,powerDeficit,M,halfKernel]
  have hzero' (a v : ℝ) : N' a v 0 = 0 := by simp [N']
  have hAi := (integrableOn_halfKernel_power ha hv hAi).const_mul D
  have hBi := (integrableOn_halfKernel_power (ha.trans hab) hw hBi).const_mul D
  have limA : Tendsto (fun t => ∫ s in 0..t, D*W a v s) atTop (𝓝 (∫ t in Ioi 0, D*W a v t)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hAi tendsto_id
  have limB : Tendsto (fun t => ∫ s in 0..t, D*W b w s) atTop (𝓝 (∫ t in Ioi 0, D*W b w t)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hBi tendsto_id
  have H := le_of_tendsto_of_tendsto limA limB (eventually_atTop.mpr ⟨1,fun t ht =>
    weighted_integral_derivative_le_from_zero hq (zero_lt_one.trans_le ht) (hN a v hv.le)
      (hN b w hw.le) (hc a v hv.le) (hc b w hw.le) ((hzero a v).trans (hzero b w).symm)
      ((hzero' a v).trans (hzero' b w).symm) hle (hW a v hv.le) (hW b w hw.le)
      (hEq a v) (hEq b w)⟩)
  rw [integral_const_mul,integral_const_mul] at H
  have hD : 0 < D := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  refine ⟨(mul_le_mul_iff_of_pos_left hD).mp H, fun hlt => ?_⟩
  have hStrict (t : ℝ) (ht : 0 < t) : N a v t < N b w t := by
    have hfirst := mul_lt_mul_of_pos_right hlt (halfKernel_pos a ht)
    have hnext := mul_le_mul_of_nonneg_left (halfKernel_mono_parameter hab ht.le) hw.le
    have hh : M a v t < M b w t := add_lt_add_right (hfirst.trans_le hnext) 1
    have hpow := pow_lt_pow_left₀ hh (hM a v t hv.le).le hd
    exact sub_lt_sub_left ((inv_lt_inv₀ (pow_pos (hM b w t hw.le) d)
      (pow_pos (hM a v t hv.le) d)).mpr hpow) 1
  have hdiff := weighted_integral_positive_of_primitive (a := q) (G := fun t => N b w t-N a v t)
    (G' := fun t => N' b w t-N' a v t) (F := fun t => D*W b w t-D*W a v t) hq
    (fun t => (hN b w hw.le t).sub (hN a v hv.le t)) ((hc b w hw.le).sub (hc a v hv.le))
    (by rw [hzero,hzero,sub_self]) (by rw [hzero',hzero',sub_self])
    (fun t ht => sub_pos.mpr (hStrict t ht))
    ((hW b w hw.le).sub (hW a v hv.le)) (hBi.sub hAi)
    (fun t ht => by rw [hEq a v t ht,hEq b w t ht,mul_sub])
  change 0 < ∫ t in Ioi (0 : ℝ), D*W b w t-D*W a v t at hdiff
  rw [integral_sub hBi hAi,integral_const_mul,integral_const_mul] at hdiff
  exact (mul_lt_mul_iff_of_pos_left hD).mp (sub_pos.mp hdiff)

theorem halfJ_mono_kernel_variance {d : ℕ} (hd : d ≠ 0) {a b q v w : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hq : q ≤ 1) (hv : 0 < v) (hvw : v ≤ w)
    (hAi : a+q-1 < ((d+1 : ℕ) : ℝ)*a) (hBi : b+q-1 < ((d+1 : ℕ) : ℝ)*b) :
    halfJ d a q v ≤ halfJ d b q w :=
  (halfJ_compare_kernel_variance hd ha hab hq hv hvw hAi hBi).1

theorem halfJ_strict_mono_variance {d : ℕ} (hd : d ≠ 0) {a b q v w : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hq : q ≤ 1) (hv : 0 < v) (hvw : v < w)
    (hAi : a+q-1 < ((d+1 : ℕ) : ℝ)*a) (hBi : b+q-1 < ((d+1 : ℕ) : ℝ)*b) :
    halfJ d a q v < halfJ d b q w :=
  (halfJ_compare_kernel_variance hd ha hab hq hv hvw.le hAi hBi).2 hvw

theorem halfJ_div_antitone_variance {d : ℕ} {a q v w : ℝ}
    (ha : 0 ≤ a) (hv : 0 < v) (hvw : v ≤ w)
    (hi : a+q-1 < ((d+1 : ℕ) : ℝ)*a) :
    halfJ d a q w/w ≤ halfJ d a q v/v := by
  have hw := hv.trans_le hvw
  have hdiv (z : ℝ) (hz : 0 < z) :
      halfJ d a q z/z = ∫ t in Ioi 0, Real.exp ((a+q-1)*t)/(1+z*halfKernel a t)^(d+1) := by
    unfold halfJ
    simp_rw [mul_div_assoc, integral_const_mul, mul_div_cancel_left₀ _ hz.ne']
  have hInt (z : ℝ) (hz : 0 < z) :
      IntegrableOn (fun t => Real.exp ((a+q-1)*t)/(1+z*halfKernel a t)^(d+1)) (Ioi 0) := by
    have h := (integrableOn_halfKernel_power ha hz hi).const_mul z⁻¹
    simpa only [IntegrableOn, mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hz.ne', one_mul] using h
  rw [hdiv v hv,hdiv w hw]
  apply setIntegral_mono_on (hInt w hw) (hInt v hv) measurableSet_Ioi
  intro t ht
  have hK := halfKernel_nonneg_all a t
  have hpos : 0 < 1+v*halfKernel a t := by positivity
  apply div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos hpos _)
  exact pow_le_pow_left₀ hpos.le (add_le_add_right (mul_le_mul_of_nonneg_right hvw hK) 1) _

end Chord
