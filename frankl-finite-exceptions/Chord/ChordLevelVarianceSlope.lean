module

public import Chord.ChordLevelDirection
public import Chord.ChordCurveAverage

@[expose] public section

/-! The variance derivative of the finite level, in terms of the
signed average in equation (8). -/

open MeasureTheory Set

namespace Chord.AnalyticKernel

noncomputable def curveSignedIntegral (d : ℕ) (p : CurveParameters) (L : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ a in Ioi 0, curveWeight d p.1 p.2.1 p.2.2 a*f a) -
    L*(∫ a in Ioi 0, curveWeight d p.1 p.2.1 p.2.2 (-a)*f (-a))

theorem curveSignedIntegral_identity_pos {d : ℕ} (hd : 0 < d) {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) {L : ℝ} (hL : 0 ≤ L) :
    0 < curveSignedIntegral d p L id := by
  have hV := hp.2.2
  have hI (σ : ℝ) (hσ : |σ| = 1) :
      IntegrableOn (fun a => a*curveWeight d p.1 p.2.1 p.2.2 (σ*a)) (Ioi 0) := by
    simpa only [pow_one] using integrableOn_curveWeight_power hd hp hσ 1
  have hP := integral_Ioi_pos_of_fn_pos (by simpa only [one_mul] using hI 1 (by norm_num))
    (fun a ha => mul_pos (mem_Ioi.mp ha) (curveWeight_pos d p.1 p.2.1 a hV.le))
  have hN := integral_Ioi_pos_of_fn_pos (by simpa only [neg_one_mul] using hI (-1) (by norm_num))
    (fun a ha => mul_pos (mem_Ioi.mp ha) (curveWeight_pos d p.1 p.2.1 (-a) hV.le))
  have h₁ (a : ℝ) : curveWeight d p.1 p.2.1 p.2.2 a*a = a*curveWeight d p.1 p.2.1 p.2.2 a := mul_comm _ _
  have h₂ (a : ℝ) : curveWeight d p.1 p.2.1 p.2.2 (-a)*(-a) = -(a*curveWeight d p.1 p.2.1 p.2.2 (-a)) := by ring
  change 0 < (∫ a in Ioi 0, curveWeight d p.1 p.2.1 p.2.2 a*a) -
    L*(∫ a in Ioi 0, curveWeight d p.1 p.2.1 p.2.2 (-a)*(-a))
  simp_rw [h₂,h₁]
  rw [integral_neg,mul_neg,sub_neg_eq_add]
  exact add_pos_of_pos_of_nonneg hP (mul_nonneg hL hN.le)

theorem curveSlope_variance_integrand (d : ℕ) (m δ V D s : ℝ) :
    curveSlope d m δ V 0 D 1 s =
      -D*(curveWeight d m δ V s*s)-
      (1+1/(d : ℝ))*(curveWeight d m δ V s*curveTau d m V s) := by
  unfold curveSlope curveTau
  ring

theorem integrableOn_curveWeight_tau {d : ℕ} (hd : 0 < d) {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) {σ : ℝ} (hσ : |σ| = 1) :
    IntegrableOn (fun a => curveWeight d p.1 p.2.1 p.2.2 (σ*a)*curveTau d p.1 p.2.2 (σ*a)) (Ioi 0) := by
  have h := (ContinuousLinearMap.apply ℝ ℝ (0,0,1)).integrable_comp
    (integrableOn_curveDifferential hd hp hσ)
  simp only [ContinuousLinearMap.apply_apply,curveDifferential_apply,curveSlope_variance_integrand,
    neg_zero,zero_mul,zero_sub] at h
  let C : ℝ := 1+1/(d : ℝ)
  have hc : 0 < C := by unfold C; positivity
  have h' := h.const_mul (-C⁻¹)
  refine h'.congr (Filter.Eventually.of_forall (fun a => ?_))
  change (-C⁻¹)*(-(C*(curveWeight d p.1 p.2.1 p.2.2 (σ*a)*
    curveTau d p.1 p.2.2 (σ*a)))) = _
  rw [neg_mul_neg,← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]

theorem finiteChordLevel_varianceDerivative_eq {d : ℕ} (hd : 0 < d) {m V L : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (hV : 0 < V) (hL : 0 < L) :
    let δ := chordLevelDeficit d m (V/(d : ℝ)) L
    let p : CurveParameters := (m,δ,V)
    levelDifferential d L m V (0,1) =
      -(1+1/(d : ℝ))*curveSignedIntegral d p L (curveTau d m V)/
        curveSignedIntegral d p L id := by
  intro δ p
  have hv : 0 < V/(d : ℝ) := div_pos hV (Nat.cast_pos.mpr hd)
  have hp : p ∈ curveParameterDomain d :=
    ⟨hm,(chordLevelDeficit_spec hd hm hv hL).1,hV⟩
  have hpos := curveSignedIntegral_identity_pos hd hp hL.le
  let D := levelDifferential d L m V (0,1)
  let F (s : ℝ) := curveWeight d m δ V s
  let C : ℝ := 1+1/(d : ℝ)
  have hI (σ : ℝ) (hσ : |σ| = 1) :
      IntegrableOn (fun a => F (σ*a)*(σ*a)) (Ioi 0) := by
    have h := (integrableOn_curveWeight_power hd hp hσ 1).const_mul σ
    refine h.congr (Filter.Eventually.of_forall (fun a => ?_))
    change σ*(a^1*F (σ*a)) = _
    ring
  have hH (σ : ℝ) (hσ : |σ| = 1) :
      IntegrableOn (fun a => F (σ*a)*curveTau d m V (σ*a)) (Ioi 0) :=
    integrableOn_curveWeight_tau hd hp hσ
  have hEq (σ : ℝ) (hσ : |σ| = 1) :
      (∫ a in Ioi 0, curveSlope d m δ V 0 D 1 (σ*a)) =
        -D*(∫ a in Ioi 0, F (σ*a)*(σ*a))-
          C*(∫ a in Ioi 0, F (σ*a)*curveTau d m V (σ*a)) := by
    simp_rw [curveSlope_variance_integrand]
    change (∫ a in Ioi 0, -D*(F (σ*a)*(σ*a))-C*(F (σ*a)*curveTau d m V (σ*a))) = _
    rw [integral_sub ((hI σ hσ).const_mul _) ((hH σ hσ).const_mul _),
      integral_const_mul,integral_const_mul]
  have h := levelDifferential_annihilates_residual hd hm hV hL (0,1)
  change reorderedResidualDifferential d L ((m,V),δ) ((0,1),D) = 0 at h
  rw [reorderedResidualDifferential_apply hd L ((m,V),δ) ((0,1),D) hp] at h
  change (∫ a in Ioi 0, curveSlope d m δ V 0 D 1 a) -
    L*(∫ a in Ioi 0, curveSlope d m δ V 0 D 1 (-a)) = 0 at h
  have hP := hEq 1 (by norm_num)
  have hN := hEq (-1) (by norm_num)
  simp only [one_mul] at hP
  simp only [neg_one_mul] at hN
  rw [hP,hN] at h
  change D = -C*curveSignedIntegral d p L (curveTau d m V)/curveSignedIntegral d p L id
  apply (eq_div_iff hpos.ne').mpr
  unfold curveSignedIntegral
  change D*((∫ a in Ioi 0, F a*a)-L*(∫ a in Ioi 0, F (-a)*(-a))) =
    -C*((∫ a in Ioi 0, F a*curveTau d m V a)-L*(∫ a in Ioi 0, F (-a)*curveTau d m V (-a)))
  linear_combination -h

end Chord.AnalyticKernel
