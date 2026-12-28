module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Joined.PoissonTiltMass

@[expose] public section

/-! Endpoint limits of the tilted tail mass in §5.1. -/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology

namespace Diffuse

private theorem tilt_centered_integrable {μ : Measure ℝ} (κ : Measure ℝ)
    (hμ : IsJumpLaw κ μ) (b t : ℝ) :
    Integrable (fun z => Real.exp (t * (z-b))) μ := by
  have h (z : ℝ) : Real.exp (t * (z-b)) = Real.exp (-t*b) * Real.exp (t*z) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [h]
  exact (hμ t).1.const_mul _

private theorem tilt_centered_mass {μ : Measure ℝ} (κ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsJumpLaw κ μ) (b t : ℝ) :
    1 - tiltedTailMass μ b t =
      (∫ z in Ioi b, Real.exp (t * (z-b)) ∂μ) / ∫ z, Real.exp (t * (z-b)) ∂μ := by
  have hi := tilt_centered_integrable κ hμ b t
  have hscale (z : ℝ) : Real.exp (t * (z-b)) = Real.exp (-t*b) * Real.exp (t*z) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpos : 0 < mgf id μ t := mgf_pos (hμ t).1
  have hsum := integral_add_compl (μ := μ) (s := Iic b) measurableSet_Iic hi
  simp only [compl_Iic] at hsum
  have he : (∫ z, Real.exp (t * (z-b)) ∂μ) = Real.exp (-t*b)*mgf id μ t := by
    simp_rw [hscale, integral_const_mul, mgf, id_eq]
  have hleft : (∫ z in Iic b, Real.exp (t * (z-b)) ∂μ) =
      Real.exp (-t*b)*mgf id (μ.restrict (Iic b)) t := by
    simp_rw [hscale, integral_const_mul, mgf, id_eq]
  rw [he, hleft] at hsum
  have hr : (∫ z in Ioi b, Real.exp (t * (z-b)) ∂μ) =
      Real.exp (-t*b)*mgf id μ t - Real.exp (-t*b)*mgf id (μ.restrict (Iic b)) t := by
    linarith only [hsum]
  rw [he, hr, tiltedTailMass]
  field_simp [(Real.exp_pos (-t*b)).ne', hpos.ne']

/-- As the tilt tends to negative infinity, every lower half-line of
positive mass receives asymptotically all of the tilted mass. -/
theorem jumpLaw_tiltedTailMass_atBot (κ μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsJumpLaw κ μ) (b : ℝ) (hb : 0 < μ.real (Iic b)) :
    Tendsto (tiltedTailMass μ b) atBot (𝓝 1) := by
  have hnum : Tendsto (fun t : ℝ => ∫ z in Ioi b, Real.exp (t * (z-b)) ∂μ) atBot (𝓝 0) := by
    have he := tendsto_integral_filter_of_dominated_convergence
      (μ := μ.restrict (Ioi b)) (l := atBot)
      (F := fun (t : ℝ) (z : ℝ) => Real.exp (t * (z-b))) (f := fun _ => (0 : ℝ))
      (fun _ => 1)
    simp only [integral_zero] at he
    apply he
    · exact Eventually.of_forall fun t =>
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).aestronglyMeasurable
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Ioi] with z hz
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_zero, Real.exp_le_exp]
      exact mul_nonpos_of_nonpos_of_nonneg ht (sub_pos.mpr hz).le
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Ioi] with z hz
      exact Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const (sub_pos.mpr hz))
  have hden (t : ℝ) (ht : t ≤ 0) : μ.real (Iic b) ≤ ∫ z, Real.exp (t * (z-b)) ∂μ := by
    have hi := tilt_centered_integrable κ hμ b t
    have hl := setIntegral_ge_of_const_le_real (μ := μ) (c := (1 : ℝ)) (s := Iic b) measurableSet_Iic
      (measure_ne_top _ _) (fun z hz => by
        rw [← Real.exp_zero, Real.exp_le_exp]
        exact mul_nonneg_of_nonpos_of_nonpos ht (sub_nonpos.mpr hz)) hi.integrableOn
    rw [one_mul] at hl
    exact hl.trans (setIntegral_le_integral (s := Iic b) hi
      (ae_of_all μ fun z => (Real.exp_pos (t*(z-b))).le))
  have htend : Tendsto (fun t => 1 - tiltedTailMass μ b t) atBot (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hnum.div_const (μ.real (Iic b)))
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      rw [tilt_centered_mass κ hμ b t]
      exact div_nonneg (integral_nonneg fun z => (Real.exp_pos _).le) (hb.le.trans (hden t ht))
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      rw [tilt_centered_mass κ hμ b t]
      exact div_le_div_of_nonneg_left (integral_nonneg fun z => (Real.exp_pos _).le) hb (hden t ht)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htend

private theorem measure_Ioi_pos_imp_exists_Ici {μ : Measure ℝ}
    (b : ℝ) (hb : 0 < μ (Ioi b)) : ∃ a > b, 0 < μ (Ici a) := by
  let Q := {a : ℚ // b < (a : ℝ)}
  have hs : Ioi b = ⋃ a : Q, Ici (a.1 : ℝ) := by
    ext x
    simp only [mem_Ioi, mem_iUnion, mem_Ici]
    constructor
    · intro hx
      obtain ⟨a,ha,hx'⟩ := exists_rat_btwn hx
      exact ⟨⟨a,ha⟩,hx'.le⟩
    · rintro ⟨a,ha⟩
      exact a.2.trans_le ha
  by_contra! hn
  have hz : μ (Ioi b) = 0 := by
    rw [hs]
    exact measure_iUnion_null (fun a : Q => nonpos_iff_eq_zero.mp (hn a.1 a.2))
  exact hb.ne' hz

/-- As the tilt tends to positive infinity, a lower half-line loses
all of its tilted mass if its complement has positive mass. -/
theorem jumpLaw_tiltedTailMass_atTop (κ μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsJumpLaw κ μ) (b : ℝ) (hb : 0 < μ (Ioi b)) :
    Tendsto (tiltedTailMass μ b) atTop (𝓝 0) := by
  obtain ⟨a,hab,ha⟩ := measure_Ioi_pos_imp_exists_Ici b hb
  have ham : 0 < μ.real (Ici a) := ENNReal.toReal_pos ha.ne' (measure_ne_top _ _)
  have htail : Tendsto (fun t : ℝ =>
      μ.real (Iic b) / μ.real (Ici a) * Real.exp (t * (b-a))) atTop (𝓝 0) := by
    have he := Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr hab))
    simpa only [Function.comp_apply, id_eq, mul_zero] using he.const_mul (μ.real (Iic b) / μ.real (Ici a))
  have hnonneg (t : ℝ) : 0 ≤ tiltedTailMass μ b t :=
    div_nonneg (integral_nonneg fun x => (Real.exp_pos (t*x)).le) (mgf_pos (hμ t).1).le
  apply squeeze_zero' (Eventually.of_forall hnonneg) ?_ htail
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hi := (hμ t).1
  change Integrable (fun x : ℝ => Real.exp (t*x)) μ at hi
  have hlo : Real.exp (t*a)*μ.real (Ici a) ≤ mgf id μ t := by
    refine (setIntegral_ge_of_const_le_real (s := Ici a) measurableSet_Ici (measure_ne_top _ _)
      (fun x hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ht)) hi.integrableOn).trans ?_
    exact setIntegral_le_integral hi (ae_of_all μ fun x => (Real.exp_pos (t*x)).le)
  have hup : mgf id (μ.restrict (Iic b)) t ≤ Real.exp (t*b)*μ.real (Iic b) :=
    calc
      _ ≤ ∫ _ in Iic b, Real.exp (t*b) ∂μ :=
        setIntegral_mono_on hi.integrableOn (integrableOn_const (measure_ne_top _ _))
          measurableSet_Iic (fun x hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ht))
      _ = _ := by simp [smul_eq_mul, mul_comm]
  have hpos : 0 < Real.exp (t*a)*μ.real (Ici a) := mul_pos (Real.exp_pos _) ham
  have hn : 0 ≤ mgf id (μ.restrict (Iic b)) t :=
    integral_nonneg fun x => (Real.exp_pos (t*x)).le
  calc
    tiltedTailMass μ b t ≤ (Real.exp (t*b)*μ.real (Iic b))/(Real.exp (t*a)*μ.real (Ici a)) :=
      (div_le_div_of_nonneg_left hn hpos hlo).trans (div_le_div_of_nonneg_right hup hpos.le)
    _ = _ := by
      rw [mul_sub, Real.exp_sub]
      ring

end Diffuse
