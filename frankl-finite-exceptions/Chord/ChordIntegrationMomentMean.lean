module

public import Chord.ChordCurveMomentsIdentity
public import Chord.ChordIntegrationConstant

@[expose] public section

/-! Integration by parts for the normalized first kernel moment. -/

open MeasureTheory Set Filter
open scoped Topology

namespace Chord.AnalyticKernel

theorem continuous_kernelMomentMean (m : ℝ) : Continuous (kernelMomentMean m) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases hs : s = 0
  · subst s
    have hz : kernelMomentMean m 0 = 0 := by simp [kernelMomentMean,g₁,g]
    rw [ContinuousAt,hz,tendsto_zero_iff_norm_tendsto_zero]
    have h : Tendsto (fun x : ℝ => |x|) (𝓝 0) (𝓝 0) := by
      have h₀ : ContinuousAt (fun x : ℝ => |x|) 0 := continuous_abs.continuousAt
      change Tendsto (fun x : ℝ => |x|) (𝓝 0) (𝓝 |(0 : ℝ)|) at h₀
      simpa only [abs_zero] using h₀
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    · exact Eventually.of_forall (fun _ => norm_nonneg _)
    · exact Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using kernelMomentMean_abs_le m x)
  · exact (hasDerivAt_kernelMomentMean hs).continuousAt

theorem curve_integration_by_parts_momentMean {d : ℕ} (hd : 0 < d) {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) (pos : Bool) :
    let σ : ℝ := if pos then 1 else -1
    ∫ a in Ioi (0 : ℝ), curveWeight d p.1 p.2.1 p.2.2 (σ*a)*
      (kernelMomentMean p.1 (σ*a)*(curveW d p.1 p.2.2 (σ*a)+curveJ p.1 p.2.1 (σ*a))-σ*a) = 0 := by
  intro σ
  let T (a : ℝ) := curveWeight d p.1 p.2.1 p.2.2 (σ*a)
  let φ := kernelMomentMean p.1
  let ψ (s : ℝ) := (s-φ s)/kernelRatio p.1 s
  let H (a : ℝ) := φ (σ*a)*(curveW d p.1 p.2.2 (σ*a)+curveJ p.1 p.2.1 (σ*a))-σ*a
  have hm := hp.1
  have hδ := hp.2.1
  have hv := hp.2.2
  have hσ : |σ| = 1 := by cases pos <;> norm_num [σ]
  have hσ' : σ ≠ 0 := by intro h; simp [h] at hσ
  have harg (a : ℝ) : σ*a = if pos then a else -a := by cases pos <;> simp [σ]
  have habs (a : ℝ) (ha : 0 ≤ a) : |σ*a| = a := by rw [abs_mul,hσ,one_mul,abs_of_nonneg ha]
  have hT : Continuous T := (continuous_curveWeight_arg d p.1 p.2.1 hv.le).comp
    (continuous_const.mul continuous_id)
  have hφ : Continuous φ := continuous_kernelMomentMean _
  have hF (a : ℝ) (ha : 0 < a) : |φ (σ*a)| ≤ a :=
    (kernelMomentMean_abs_le _ _).trans_eq (habs a ha.le)
  have hf (a : ℝ) (ha : 0 < a) :
      curveIntegrationByPartsIntegrand d p.1 p.2.1 p.2.2 φ ψ (σ*a) = T a*H a :=
    curveIntegrationByParts_mean_form (mul_ne_zero hσ' ha.ne')
  have hR : ContinuousWithinAt (fun a => kernelRatio p.1 (σ*a)) (Ici 0) 0 := by
    simp_rw [harg]
    exact kernelRatio_continuousWithinAt_origin pos hm
  have hcont : ContinuousWithinAt (fun a => kernelRatio p.1 (σ*a)*φ (σ*a)*T a) (Ici 0) 0 :=
    (hR.mul (hφ.comp (continuous_const.mul continuous_id)).continuousAt.continuousWithinAt).mul
      hT.continuousAt.continuousWithinAt
  have hlim : Tendsto (fun a => kernelRatio p.1 (σ*a)*φ (σ*a)*T a) atTop (𝓝 0) := by
    have h := tendsto_pow_curveWeight_halfLine_zero (d := d) (m := p.1) (δ := p.2.1)
      pos ⟨hm.1.le,hm.2.le⟩ (div_pos hv (Nat.cast_pos.mpr hd)) hδ.1 hδ.2 2
    simp_rw [← harg] at h
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    · exact Eventually.of_forall (fun _ => norm_nonneg _)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      have hP : 0 ≤ T a := (curveWeight_pos d p.1 p.2.1 (σ*a) hv.le).le
      have hR' : |kernelRatio p.1 (σ*a)| ≤ a := by rw [harg]; exact (kernelRatio_halfLine_bounds pos hm ha).1
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hP,pow_two]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hR' (hF a ha) (abs_nonneg _) ha.le) hP
  have hI : IntegrableOn (fun a => T a*H a) (Ioi 0) := by
    let C := (d : ℝ)+3
    let B := 1+|p.2.1|
    have h₁ := integrableOn_curveWeight_power hd hp hσ 1
    have h₂ := integrableOn_curveWeight_power hd hp hσ 2
    have hB : IntegrableOn (fun a => C*(a*T a)+B*(a^2*T a)) (Ioi 0) := by
      simp only [pow_one] at h₁
      exact (h₁.const_mul C).add (h₂.const_mul B)
    apply hB.mono'
    · have hJ : Measurable (curveJ p.1 p.2.1) := by
        have hR := measurable_kernelRatio p.1
        unfold curveJ
        fun_prop
      have hW : Continuous (curveW d p.1 p.2.2) := by
        unfold curveW curveTau
        have hg : Continuous (g p.1) := continuous_iff_continuousAt.mpr fun s => (hasDerivAt_g p.1 s).continuousAt
        have hn : Continuous (curveDenominator d p.1 p.2.2) := by unfold curveDenominator; fun_prop
        exact (hg.div hn fun s => (curveDenominator_pos d p.1 s hv.le).ne').const_mul _
      exact (by unfold H; fun_prop : Measurable (fun a => T a*H a)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with a ha
      have ha' := mem_Ioi.mp ha
      have hP : 0 ≤ T a := (curveWeight_pos d p.1 p.2.1 (σ*a) hv.le).le
      have hW := curveW_nonneg_le_dimension hd p.1 (σ*a) hv.le
      have hJ := curveJ_abs_le_linear pos (δ := p.2.1) hm ha'
      rw [← harg] at hJ
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hP]
      have hbar : |curveW d p.1 p.2.2 (σ*a)+curveJ p.1 p.2.1 (σ*a)| ≤ C-1+B*a := by
        have h := abs_add_le (curveW d p.1 p.2.2 (σ*a)) (curveJ p.1 p.2.1 (σ*a))
        rw [abs_of_nonneg hW.1] at h
        dsimp [C,B]
        linarith only [h,hW.2,hJ]
      have hH : |H a| ≤ a*(C-1+B*a)+a := by
        unfold H
        refine (abs_sub _ _).trans ?_
        rw [abs_mul,habs a ha'.le]
        exact add_le_add_left (mul_le_mul (hF a ha') hbar (abs_nonneg _) ha'.le) a
      exact (mul_le_mul_of_nonneg_left hH hP).trans_eq (by ring)
  have hae := ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi
  have heq : (fun a => curveIntegrationByPartsIntegrand d p.1 p.2.1 p.2.2 φ ψ (σ*a)) =ᵐ[volume.restrict (Ioi 0)]
      (fun a => T a*H a) := hae.mono (fun a ha => hf a ha)
  rw [← integral_congr_ae heq]
  apply curve_integration_by_parts_on_halfLine hd hv.le hσ' _ hcont hlim (hI.congr heq.symm)
  intro a ha
  exact hasDerivAt_kernelMomentMean (mul_ne_zero hσ' (mem_Ioi.mp ha).ne')

end Chord.AnalyticKernel
