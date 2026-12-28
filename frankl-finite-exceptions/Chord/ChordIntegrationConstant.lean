module

public import Chord.ChordCurveIntegrationBounds
public import Chord.ChordCurveMoments

@[expose] public section

/-! The constant test function in the signed integration-by-parts
identity, checked on each half of the finite curve. -/

open Set MeasureTheory Filter
open scoped Topology

namespace Chord.AnalyticKernel

theorem measurable_kernelRatio (m : ℝ) : Measurable (kernelRatio m) := by
  unfold kernelRatio
  have h : Continuous (g m) := continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_g m s).continuousAt
  exact h.measurable.div (by unfold integrand; fun_prop)

theorem integrableOn_curve_constant_parts {d : ℕ} (hd : 0 < d) {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) (pos : Bool) :
    let σ : ℝ := if pos then 1 else -1
    IntegrableOn (fun a => curveWeight d p.1 p.2.1 p.2.2 (σ*a)*
      (curveW d p.1 p.2.2 (σ*a)-1+curveJ p.1 p.2.1 (σ*a))) (Ioi 0) := by
  intro σ
  have hm : p.1 ∈ Ioo (0 : ℝ) 1 := hp.1
  have hV := hp.2.2
  have hσ : |σ| = 1 := by cases pos <;> norm_num [σ]
  have harg (a : ℝ) : σ*a = if pos then a else -a := by cases pos <;> simp [σ]
  let F (a : ℝ) := curveWeight d p.1 p.2.1 p.2.2 (σ*a)
  let C := (d : ℝ)+3
  let B := 1+|p.2.1|
  have hFC : Continuous F := (continuous_curveWeight_arg d p.1 p.2.1 hV.le).comp
    (continuous_const.mul continuous_id)
  have hF₀ := integrableOn_curveWeight_power hd hp hσ 0
  have hF₁ := integrableOn_curveWeight_power hd hp hσ 1
  have hD : IntegrableOn (fun a => C*F a+B*(a*F a)) (Ioi 0) := by
    simp only [pow_zero,one_mul] at hF₀
    simp only [pow_one] at hF₁
    exact (hF₀.const_mul C).add (hF₁.const_mul B)
  have hI : IntegrableOn (fun a => F a*(curveW d p.1 p.2.2 (σ*a)-1+
      curveJ p.1 p.2.1 (σ*a))) (Ioi 0) := by
    apply hD.mono'
    · have hρ := measurable_kernelRatio p.1
      have hJ : Measurable (curveJ p.1 p.2.1) := by unfold curveJ; fun_prop
      have hW : Continuous (curveW d p.1 p.2.2) := by
        unfold curveW curveTau
        have hg : Continuous (g p.1) := continuous_iff_continuousAt.mpr fun s =>
          (hasDerivAt_g p.1 s).continuousAt
        have hN : Continuous (curveDenominator d p.1 p.2.2) := by unfold curveDenominator; fun_prop
        exact (hg.div hN (fun s => (curveDenominator_pos d p.1 s hV.le).ne')).const_mul _
      exact (by fun_prop : Measurable (fun a => F a*(curveW d p.1 p.2.2 (σ*a)-1+
        curveJ p.1 p.2.1 (σ*a)))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with a ha
      have hF := (curveWeight_pos d p.1 p.2.1 (σ*a) hV.le).le
      have hW := curveW_nonneg_le_dimension hd p.1 (σ*a) hV.le
      have hJ := curveJ_abs_le_linear pos (δ := p.2.1) hm (mem_Ioi.mp ha)
      rw [← harg] at hJ
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ F a from hF)]
      have hA := (abs_add_le (curveW d p.1 p.2.2 (σ*a)-1) (curveJ p.1 p.2.1 (σ*a))).trans
        (add_le_add (abs_sub (curveW d p.1 p.2.2 (σ*a)) (1 : ℝ)) hJ)
      rw [abs_one,abs_of_nonneg hW.1] at hA
      have hB : |curveW d p.1 p.2.2 (σ*a)-1+curveJ p.1 p.2.1 (σ*a)| ≤ C+B*a := by
        dsimp only [B,C]
        linarith only [hA,hW.2]
      exact (mul_le_mul_of_nonneg_left hB hF).trans_eq (by ring)
  exact hI

theorem curve_integration_by_parts_constant {d : ℕ} (hd : 0 < d) {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) (pos : Bool) :
    let σ : ℝ := if pos then 1 else -1
    ∫ a in Ioi (0 : ℝ), curveWeight d p.1 p.2.1 p.2.2 (σ*a)*
      (curveW d p.1 p.2.2 (σ*a)-1+curveJ p.1 p.2.1 (σ*a)) = 0 := by
  intro σ
  have hm : p.1 ∈ Ioo (0 : ℝ) 1 := hp.1
  have hδ := hp.2.1
  have hV := hp.2.2
  have hs : σ ≠ 0 := by cases pos <;> norm_num [σ]
  have harg (a : ℝ) : σ*a = if pos then a else -a := by cases pos <;> simp [σ]
  let F (a : ℝ) := curveWeight d p.1 p.2.1 p.2.2 (σ*a)
  have hFC : Continuous F := (continuous_curveWeight_arg d p.1 p.2.1 hV.le).comp
    (continuous_const.mul continuous_id)
  have hI := integrableOn_curve_constant_parts hd hp pos
  have hcont : ContinuousWithinAt (fun a => kernelRatio p.1 (σ*a)*F a) (Ici 0) 0 := by
    have hρ := kernelRatio_continuousWithinAt_origin pos hm
    simp_rw [← harg] at hρ
    exact hρ.mul hFC.continuousAt.continuousWithinAt
  have htail : Tendsto (fun a => kernelRatio p.1 (σ*a)*F a) atTop (𝓝 0) := by
    have hP := tendsto_pow_curveWeight_halfLine_zero (d := d) (m := p.1) (δ := p.2.1)
      pos ⟨hm.1.le,hm.2.le⟩ (div_pos hV (Nat.cast_pos.mpr hd)) hδ.1 hδ.2 1
    simp_rw [pow_one,← harg] at hP
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hP
    · exact Eventually.of_forall (fun _ => norm_nonneg _)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (curveWeight_pos d p.1 p.2.1 (σ*a) hV.le)]
      exact mul_le_mul_of_nonneg_right
        (by rw [harg]; exact (kernelRatio_halfLine_bounds pos hm ha).1)
        (curveWeight_pos d p.1 p.2.1 (σ*a) hV.le).le
  have hDeriv (a : ℝ) (_ha : a ∈ Ioi (0 : ℝ)) :
      HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 (σ*a) := hasDerivAt_const _ _
  have hinter : IntegrableOn (fun a => curveIntegrationByPartsIntegrand d p.1 p.2.1 p.2.2
      (fun _ => 1) (fun _ => 0) (σ*a)) (Ioi 0) := by
    simpa only [curveIntegrationByPartsIntegrand,one_mul,mul_zero,sub_zero] using hI
  have h := curve_integration_by_parts_on_halfLine hd
    (m := p.1) (δ := p.2.1) (V := p.2.2) (σ := σ) (φ := fun _ => 1) (φ' := fun _ => 0)
    hV.le hs hDeriv (by simpa only [mul_one] using hcont) (by simpa only [mul_one] using htail) hinter
  simpa only [curveIntegrationByPartsIntegrand,one_mul,mul_zero,sub_zero] using h

end Chord.AnalyticKernel
