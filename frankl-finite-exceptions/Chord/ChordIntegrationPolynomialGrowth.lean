module

public import Chord.ChordIntegrationConstant

@[expose] public section

/-! The half-line integration-by-parts formula for test functions
whose growth and weighted derivatives are bounded by a polynomial. -/

open Set Filter MeasureTheory
open scoped Topology

namespace Chord.AnalyticKernel

theorem curve_integration_by_parts_polynomialGrowth {d : ℕ} (hd : 0 < d) {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) (pos : Bool) {φ φ' : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (n : ℕ) (hφ : Measurable φ) (hφ' : Measurable φ')
    (hDer : ∀ a : ℝ, 0 < a →
      let s := if pos then a else -a
      HasDerivAt φ (φ' s) s)
    (hB : ∀ a : ℝ, 0 < a →
      let s := if pos then a else -a
      |φ s| ≤ C*(1+a^n) ∧ |kernelRatio p.1 s*φ' s| ≤ C*(1+a^n)) :
    let σ : ℝ := if pos then 1 else -1
    ∫ a in Ioi (0 : ℝ), curveIntegrationByPartsIntegrand d p.1 p.2.1 p.2.2 φ φ' (σ*a) = 0 := by
  intro σ
  let m := p.1
  let δ := p.2.1
  let V := p.2.2
  let T (a : ℝ) := curveWeight d m δ V (σ*a)
  let ρ (a : ℝ) := kernelRatio m (σ*a)
  let J (a : ℝ) := curveW d m V (σ*a)-1+curveJ m δ (σ*a)
  let K := (d : ℝ)+4
  let B := 1+|δ|
  have hm := hp.1
  have hv := hp.2.2
  have hσ : |σ| = 1 := by cases pos <;> norm_num [σ]
  have hσ' : σ ≠ 0 := by intro h; simp [h] at hσ
  have harg (a : ℝ) : σ*a = if pos then a else -a := by cases pos <;> simp [σ]
  have hT : Continuous T :=
    (continuous_curveWeight_arg d m δ hv.le).comp (continuous_const.mul continuous_id)
  have hρ (a : ℝ) (ha : 0 < a) : |ρ a| ≤ a := by
    unfold ρ
    rw [harg]
    exact (kernelRatio_halfLine_bounds pos hm ha).1
  have hφBound (a : ℝ) (ha : 0 < a) : |φ (σ*a)| ≤ C*(1+a^n) := by
    rw [harg]
    exact (hB a ha).1
  have hρ₀ : ρ 0 = 0 := by simp [ρ,kernelRatio,g]
  have hcont : ContinuousWithinAt (fun a => ρ a*φ (σ*a)*T a) (Ici 0) 0 := by
    change Tendsto (fun a => ρ a*φ (σ*a)*T a) (𝓝[Ici 0] 0) (𝓝 (ρ 0*φ (σ*0)*T 0))
    rw [hρ₀,zero_mul,zero_mul,tendsto_zero_iff_norm_tendsto_zero]
    have hMajor : Continuous (fun a : ℝ => a*(C*(1+a^n))*T a) := by fun_prop
    have hzero : Tendsto (fun a : ℝ => a*(C*(1+a^n))*T a) (𝓝[Ici 0] 0) (𝓝 0) := by
      have h := hMajor.continuousAt.continuousWithinAt (s := Ici (0 : ℝ)) (x := 0)
      change Tendsto _ _ (𝓝 (0*(C*(1+(0 : ℝ)^n))*T 0)) at h
      simpa only [zero_mul] using h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    · exact Eventually.of_forall (fun _ => norm_nonneg _)
    · filter_upwards [self_mem_nhdsWithin (α := ℝ) (s := Ici (0 : ℝ)) (a := 0)] with a ha
      rcases (mem_Ici.mp ha).eq_or_lt with h | ha'
      · subst a
        rw [hρ₀,zero_mul,zero_mul,norm_zero,zero_mul,zero_mul]
      · have hT₀ : 0 ≤ T a := (curveWeight_pos d m δ (σ*a) hv.le).le
        rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hT₀]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hρ a ha') (hφBound a ha') (abs_nonneg _) ha'.le) hT₀
  have hlim : Tendsto (fun a => ρ a*φ (σ*a)*T a) atTop (𝓝 0) := by
    have h (k : ℕ) : Tendsto (fun a => a^k*T a) atTop (𝓝 0) := by
      unfold T
      simp_rw [harg]
      exact tendsto_pow_curveWeight_halfLine_zero pos ⟨hm.1.le,hm.2.le⟩
        (div_pos hv (Nat.cast_pos.mpr hd)) hp.2.1.1 hp.2.1.2 k
    have hzero := ((h 1).add (h (n+1))).const_mul C
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero,mul_zero] using hzero)
    · exact Eventually.of_forall (fun _ => norm_nonneg _)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      have hT₀ : 0 ≤ T a := (curveWeight_pos d m δ (σ*a) hv.le).le
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hT₀]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul (hρ a ha) (hφBound a ha) (abs_nonneg _) ha.le) hT₀).trans_eq
        (by rw [pow_one,pow_succ]; ring)
  have hI : IntegrableOn (fun a => curveIntegrationByPartsIntegrand d m δ V φ φ' (σ*a)) (Ioi 0) := by
    have h (k : ℕ) := integrableOn_curveWeight_power hd hp hσ k
    let M (a : ℝ) := C*(K*(a^0*T a)+B*(a^1*T a)+K*(a^n*T a)+B*(a^(n+1)*T a))
    have hM : IntegrableOn M (Ioi 0) :=
      (((((h 0).const_mul K).add ((h 1).const_mul B)).add ((h n).const_mul K)).add
        ((h (n+1)).const_mul B)).const_mul C
    apply hM.mono'
    · have hρ := measurable_kernelRatio m
      have hJ : Measurable (curveJ m δ) := by unfold curveJ; fun_prop
      have hW : Continuous (curveW d m V) := by
        unfold curveW curveTau
        have hg : Continuous (g m) := continuous_iff_continuousAt.mpr fun s => (hasDerivAt_g m s).continuousAt
        have hD : Continuous (curveDenominator d m V) := by unfold curveDenominator; fun_prop
        exact (hg.div hD (fun s => (curveDenominator_pos d m s hv.le).ne')).const_mul _
      change AEStronglyMeasurable (fun a => T a*(φ (σ*a)*J a-ρ a*φ' (σ*a))) _
      exact (by unfold J ρ; fun_prop :
        Measurable (fun a : ℝ => T a*(φ (σ*a)*J a-ρ a*φ' (σ*a)))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with a ha
      have ha' := mem_Ioi.mp ha
      have hT₀ : 0 ≤ T a := (curveWeight_pos d m δ (σ*a) hv.le).le
      have hW := curveW_nonneg_le_dimension hd m (σ*a) hv.le
      have hJ := curveJ_abs_le_linear pos (δ := δ) hm ha'
      rw [← harg] at hJ
      have hJ' : |J a| ≤ K-1+B*a := by
        have hA := (abs_add_le (curveW d m V (σ*a)-1) (curveJ m δ (σ*a))).trans
          (add_le_add (abs_sub (curveW d m V (σ*a)) (1 : ℝ)) hJ)
        rw [abs_one,abs_of_nonneg hW.1] at hA
        dsimp [K,B,J]
        linarith only [hA,hW.2]
      have hφ₀ : |φ (σ*a)| ≤ C*(1+a^n) := by rw [harg]; exact (hB a ha').1
      have hφ₁ : |ρ a*φ' (σ*a)| ≤ C*(1+a^n) := by unfold ρ; rw [harg]; exact (hB a ha').2
      change ‖T a*(φ (σ*a)*J a-ρ a*φ' (σ*a))‖ ≤ M a
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hT₀]
      have h₀ := abs_sub (φ (σ*a)*J a) (ρ a*φ' (σ*a))
      rw [abs_mul (φ (σ*a)) (J a)] at h₀
      have h₁ := mul_le_mul hφ₀ hJ' (abs_nonneg _) (by positivity : 0 ≤ C*(1+a^n))
      exact (mul_le_mul_of_nonneg_left (h₀.trans (add_le_add h₁ hφ₁)) hT₀).trans_eq (by
        unfold M
        rw [pow_zero,pow_one,pow_succ]
        ring)
  exact curve_integration_by_parts_on_halfLine hd hv.le hσ'
    (fun a ha => by rw [harg]; exact hDer a (mem_Ioi.mp ha)) hcont hlim hI

end Chord.AnalyticKernel
