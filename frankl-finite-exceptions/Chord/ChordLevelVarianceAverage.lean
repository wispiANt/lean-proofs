module

public import Chord.ChordIntegrationConstant
public import Chord.ChordLevelVarianceSlope

@[expose] public section

/-! The variance derivative is the signed first average of `j-1/2`
in equation (8). -/

open Set MeasureTheory Filter

namespace Chord.AnalyticKernel

theorem curveSignedIntegral_constant_variance_identity {d : ℕ} (hd : 0 < d) {m V L : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (hV : 0 < V) (hL : 0 < L) :
    let δ := chordLevelDeficit d m (V/(d : ℝ)) L
    let p : CurveParameters := (m,δ,V)
    curveSignedIntegral d p L (fun s => curveJ m δ s-1/2) =
      -(1+1/(d : ℝ))*V*curveSignedIntegral d p L (curveTau d m V) := by
  intro δ p
  let T (s : ℝ) := curveWeight d m δ V s
  let C : ℝ := (1+1/(d : ℝ))*V
  let τ := curveTau d m V
  let j := curveJ m δ
  have hv : 0 < V/(d : ℝ) := div_pos hV (Nat.cast_pos.mpr hd)
  have hp : p ∈ curveParameterDomain d := ⟨hm,(chordLevelDeficit_spec hd hm hv hL).1,hV⟩
  have himplement (σ : ℝ) (hσ : |σ| = 1) :
      IntegrableOn (fun a => T (σ*a)*τ (σ*a)) (Ioi 0) :=
    integrableOn_curveWeight_tau hd hp hσ
  have hT (σ : ℝ) (hσ : |σ| = 1) : IntegrableOn (fun a => T (σ*a)) (Ioi 0) := by
    simpa only [pow_zero,one_mul] using integrableOn_curveWeight_power hd hp hσ 0
  have hJ (σ : ℝ) (hσ : |σ| = 1) : IntegrableOn (fun a => T (σ*a)*(j (σ*a)-1/2)) (Ioi 0) := by
    have hjM : Measurable (fun s => j s) := by
      unfold j curveJ
      have hρ := measurable_kernelRatio m
      fun_prop
    have hTM : Continuous T := continuous_curveWeight_arg d m δ hV.le
    let B := 1+|δ|
    have hInt₁ : IntegrableOn (fun a => a*T (σ*a)) (Ioi 0) := by
      simpa only [pow_one] using integrableOn_curveWeight_power hd hp hσ 1
    have hInt : IntegrableOn (fun a => (3/2)*T (σ*a)+B*(a*T (σ*a))) (Ioi 0) :=
      ((hT σ hσ).const_mul _).add (hInt₁.const_mul _)
    apply hInt.mono' (by
      exact (by fun_prop : Measurable (fun a => T (σ*a)*(j (σ*a)-1/2))).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with a ha
    have hpos := (curveWeight_pos d m δ (σ*a) hV.le).le
    have hs := abs_eq_abs.mp (show |σ| = |(1 : ℝ)| by simpa only [abs_one] using hσ)
    have hB : |j (σ*a)| ≤ 1+B*a := by
      rcases hs with rfl | rfl
      · simpa only [one_mul,ite_true] using curveJ_abs_le_linear true (δ := δ) hm (mem_Ioi.mp ha)
      · simpa only [neg_one_mul,Bool.false_eq_true,ite_false] using
          curveJ_abs_le_linear false (δ := δ) hm (mem_Ioi.mp ha)
    have hJ' : |j (σ*a)-1/2| ≤ 3/2+B*a := by
      have h := abs_sub (j (σ*a)) (1/2 : ℝ)
      norm_num at h
      linarith only [h,hB]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ T (σ*a) from hpos)]
    exact (mul_le_mul_of_nonneg_left hJ' hpos).trans_eq (by ring)
  have hConst (pos : Bool) :
      let σ : ℝ := if pos then 1 else -1
      C*(∫ a in Ioi 0, T (σ*a)*τ (σ*a))-(1/2)*(∫ a in Ioi 0, T (σ*a))+
          (∫ a in Ioi 0, T (σ*a)*(j (σ*a)-1/2)) = 0 := by
    intro σ
    have hσ : |σ| = 1 := by cases pos <;> norm_num [σ]
    have h := curve_integration_by_parts_constant hd hp pos
    change (∫ a in Ioi 0, T (σ*a)*(C*τ (σ*a)-1+j (σ*a))) = 0 at h
    have hSplit (a : ℝ) :
        T (σ*a)*(C*τ (σ*a)-1+j (σ*a)) =
          C*(T (σ*a)*τ (σ*a))-(1/2)*T (σ*a)+T (σ*a)*(j (σ*a)-1/2) := by ring
    simp_rw [hSplit] at h
    let g₁ (t : ℝ) := C*(T (σ*t)*τ (σ*t))
    let g₂ (t : ℝ) := (1/2)*T (σ*t)
    let g₃ (t : ℝ) := T (σ*t)*(j (σ*t)-1/2)
    have h₁ : IntegrableOn g₁ (Ioi 0) := (himplement σ hσ).const_mul C
    have h₂ : IntegrableOn g₂ (Ioi 0) := (hT σ hσ).const_mul _
    have h₃ : IntegrableOn g₃ (Ioi 0) := hJ σ hσ
    change (∫ t in Ioi 0, (g₁ - g₂) t+g₃ t) = 0 at h
    rw [integral_add (h₁.sub h₂) h₃] at h
    simp only [Pi.sub_apply] at h
    rw [integral_sub h₁ h₂] at h
    unfold g₁ g₂ g₃ at h
    rwa [integral_const_mul,integral_const_mul] at h
  have hPlus := hConst true
  have hMinus := hConst false
  simp only [ite_true,one_mul] at hPlus
  simp only [Bool.false_eq_true,ite_false,neg_one_mul] at hMinus
  have hR : (∫ a in Ioi 0, T a)-L*(∫ a in Ioi 0, T (-a)) = 0 :=
    (chordCurveResidual_eq_zero_iff m δ V L hv hm.1 hp.2.1.2).mpr
      (chordLevelDeficit_spec hd hm hv hL).2
  have hScale : -(1+1/(d : ℝ))*V = -C := by unfold C; ring
  rw [hScale]
  change (∫ a in Ioi 0, T a*(j a-1/2))-L*(∫ a in Ioi 0, T (-a)*(j (-a)-1/2)) =
    -C*((∫ a in Ioi 0, T a*τ a)-L*(∫ a in Ioi 0, T (-a)*τ (-a)))
  linear_combination hPlus-L*hMinus+(1/2)*hR

end Chord.AnalyticKernel
