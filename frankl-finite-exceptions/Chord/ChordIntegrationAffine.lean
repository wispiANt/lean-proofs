module

public import Chord.ChordIntegrationConstant

@[expose] public section

/-! Integration by parts for the affine correction coefficients
of the pointwise bounds, with either signed half-line. -/

open Set Filter MeasureTheory
open scoped Topology

namespace Chord.AnalyticKernel

theorem curve_integration_by_parts_affine {d : ℕ} (hd : 0 < d) {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) (pos : Bool) (A B : ℝ) :
    let σ : ℝ := if pos then 1 else -1
    ∫ a in Ioi (0 : ℝ), curveIntegrationByPartsIntegrand d p.1 p.2.1 p.2.2
      (fun s => s*(A+B*s)) (fun s => A+2*B*s) (σ*a) = 0 := by
  intro σ
  let F (a : ℝ) := curveWeight d p.1 p.2.1 p.2.2 (σ*a)
  let ρ (a : ℝ) := kernelRatio p.1 (σ*a)
  let φ (s : ℝ) := s*(A+B*s)
  let ψ (s : ℝ) := A+2*B*s
  let J (a : ℝ) := curveW d p.1 p.2.2 (σ*a)-1+curveJ p.1 p.2.1 (σ*a)
  have hm := hp.1
  have hδ := hp.2.1
  have hv := hp.2.2
  have hσ : |σ| = 1 := by cases pos <;> norm_num [σ]
  have hσ' : σ ≠ 0 := by intro h; simp [h] at hσ
  have harg (a : ℝ) : σ*a = if pos then a else -a := by cases pos <;> simp [σ]
  have hF : Continuous F := (continuous_curveWeight_arg d p.1 p.2.1 hv.le).comp
    (continuous_const.mul continuous_id)
  have hρC : ContinuousWithinAt ρ (Ici 0) 0 := by
    unfold ρ
    simp_rw [harg]
    exact kernelRatio_continuousWithinAt_origin pos hm
  have hφC : Continuous (fun a : ℝ => φ (σ*a)) := by unfold φ; fun_prop
  have hcont : ContinuousWithinAt (fun a => ρ a*φ (σ*a)*F a) (Ici 0) 0 :=
    (hρC.mul hφC.continuousAt.continuousWithinAt).mul hF.continuousAt.continuousWithinAt
  have hφ (a : ℝ) : HasDerivAt φ (ψ (σ*a)) (σ*a) := by
    have h := (hasDerivAt_id (σ*a)).mul
      (((hasDerivAt_id (σ*a)).const_mul B).const_add A)
    convert h using 1
    · rfl
    · unfold ψ
      simp only [id_eq,one_mul,mul_one]
      ring
  have hρ (a : ℝ) (ha : 0 < a) : |ρ a| ≤ a := by
    unfold ρ
    rw [harg]
    exact (kernelRatio_halfLine_bounds pos hm ha).1
  have hφBound (a : ℝ) (ha : 0 < a) : |φ (σ*a)| ≤ a*(|A|+|B| *a) := by
    have habs : |σ*a| = a := by rw [abs_mul,hσ,one_mul,abs_of_pos ha]
    unfold φ
    rw [abs_mul,habs]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (by rw [abs_mul,habs])) ha.le
  have hlim : Tendsto (fun a => ρ a*φ (σ*a)*F a) atTop (𝓝 0) := by
    have hExp (n : ℕ) : Tendsto (fun a => a^n*F a) atTop (𝓝 0) := by
      unfold F
      simp_rw [harg]
      exact tendsto_pow_curveWeight_halfLine_zero pos ⟨hm.1.le,hm.2.le⟩
        (div_pos hv (Nat.cast_pos.mpr hd)) hδ.1 hδ.2 n
    have hMajor := ((hExp 2).const_mul |A|).add ((hExp 3).const_mul |B|)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero,add_zero] using hMajor)
    · exact Eventually.of_forall (fun _ => norm_nonneg _)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      have hpos : 0 ≤ F a := (curveWeight_pos d p.1 p.2.1 (σ*a) hv.le).le
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hpos]
      have h := mul_le_mul (hρ a ha) (hφBound a ha) (abs_nonneg _) ha.le
      exact (mul_le_mul_of_nonneg_right h hpos).trans_eq (by ring)
  have hI : IntegrableOn (fun a => curveIntegrationByPartsIntegrand d p.1 p.2.1 p.2.2 φ ψ (σ*a))
      (Ioi 0) := by
    let C := (d : ℝ)+3
    let E := 1+|p.2.1|
    let C₁ := |A| *(C+1)
    let C₂ := |A| *E+|B| *(C+2)
    let C₃ := |B| *E
    have hI₁ := integrableOn_curveWeight_power hd hp hσ 1
    have hI₂ := integrableOn_curveWeight_power hd hp hσ 2
    have hI₃ := integrableOn_curveWeight_power hd hp hσ 3
    have hMajor : IntegrableOn (fun a => C₁*(a*F a)+C₂*(a^2*F a)+C₃*(a^3*F a)) (Ioi 0) := by
      simp only [pow_one] at hI₁
      exact ((hI₁.const_mul C₁).add (hI₂.const_mul C₂)).add (hI₃.const_mul C₃)
    apply hMajor.mono'
    · have hρM := measurable_kernelRatio p.1
      have hJ : Measurable (curveJ p.1 p.2.1) := by unfold curveJ; fun_prop
      have hg : Continuous (g p.1) := continuous_iff_continuousAt.mpr fun s => (hasDerivAt_g p.1 s).continuousAt
      have hn : Continuous (curveDenominator d p.1 p.2.2) := by unfold curveDenominator; fun_prop
      have hw : Continuous (curveW d p.1 p.2.2) := by
        unfold curveW curveTau
        exact (hg.div hn fun s => (curveDenominator_pos d p.1 s hv.le).ne').const_mul _
      have hψ : Continuous ψ := by unfold ψ; fun_prop
      change AEStronglyMeasurable (fun a => F a*(φ (σ*a)*J a-ρ a*ψ (σ*a))) _
      exact (by unfold J ρ; fun_prop : Measurable (fun a => F a*(φ (σ*a)*J a-ρ a*ψ (σ*a)))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with a ha
      have ha' := mem_Ioi.mp ha
      have hpos : 0 ≤ F a := (curveWeight_pos d p.1 p.2.1 (σ*a) hv.le).le
      have hW := curveW_nonneg_le_dimension hd p.1 (σ*a) hv.le
      have hJ := curveJ_abs_le_linear pos (δ := p.2.1) hm ha'
      rw [← harg] at hJ
      have hJ' : |J a| ≤ C+E*a := by
        unfold J
        have hA := (abs_add_le (curveW d p.1 p.2.2 (σ*a)-1) (curveJ p.1 p.2.1 (σ*a))).trans
          (add_le_add (abs_sub (curveW d p.1 p.2.2 (σ*a)) (1 : ℝ)) hJ)
        rw [abs_one,abs_of_nonneg hW.1] at hA
        dsimp only [C,E]
        linarith only [hA,hW.2]
      have habs : |σ*a| = a := by rw [abs_mul,hσ,one_mul,abs_of_pos ha']
      have hψ' : |ψ (σ*a)| ≤ |A|+2*|B| *a := by
        unfold ψ
        exact (abs_add_le _ _).trans (by rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),habs])
      change ‖F a*(φ (σ*a)*J a-ρ a*ψ (σ*a))‖ ≤ _
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hpos]
      have h₁ := mul_le_mul (hφBound a ha') hJ' (abs_nonneg _) (by positivity)
      have h₂ := mul_le_mul (hρ a ha') hψ' (abs_nonneg _) ha'.le
      have h := (abs_sub (φ (σ*a)*J a) (ρ a*ψ (σ*a))).trans (by
        simp only [abs_mul]
        exact add_le_add h₁ h₂)
      exact (mul_le_mul_of_nonneg_left h hpos).trans_eq (by unfold C₁ C₂ C₃; ring)
  exact curve_integration_by_parts_on_halfLine hd (φ := φ) (φ' := ψ) hv.le hσ'
    (fun a _ => hφ a) hcont hlim hI

end Chord.AnalyticKernel
