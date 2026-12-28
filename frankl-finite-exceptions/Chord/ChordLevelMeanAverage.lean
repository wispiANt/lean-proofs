module

public import Chord.ChordIntegrationMomentMean
public import Chord.ChordLevelVarianceSlope

@[expose] public section

/-! The finite mean slope is obtained from the first moment
integration by parts on the level curve. -/

open MeasureTheory Set Filter

namespace Chord.AnalyticKernel

theorem curveSignedIntegral_meanIdentity {d : ℕ} (hd : 0 < d) {m V L : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (hV : 0 < V) (hL : 0 < L) :
    let δ := chordLevelDeficit d m (V/(d : ℝ)) L
    let p : CurveParameters := (m,δ,V)
    (-levelDifferential d L m V (1,0)) * curveSignedIntegral d p L id =
      curveSignedIntegral d p L (fun s => curveJ m δ s*kernelMomentMean m s) := by
  intro δ p
  let T (s : ℝ) := curveWeight d m δ V s
  let j := curveJ m δ
  let w := curveW d m V
  let φ := kernelMomentMean m
  let k := levelDifferential d L m V (1,0)
  have hv : 0 < V/(d : ℝ) := div_pos hV (Nat.cast_pos.mpr hd)
  have hp : p ∈ curveParameterDomain d := ⟨hm,(chordLevelDeficit_spec hd hm hv hL).1,hV⟩
  have hφ : Continuous φ := continuous_kernelMomentMean m
  have hT : Continuous T := continuous_curveWeight_arg d m δ hV.le
  have hj : Measurable j := by
    have hr := measurable_kernelRatio m
    unfold j curveJ
    fun_prop
  have hh (pos : Bool) :
      let σ : ℝ := if pos then 1 else -1
      (∫ a in Ioi 0, curveSlope d m δ V 1 k 0 (σ*a)) =
       -k*(∫ a in Ioi 0, T (σ*a)*(σ*a)) -
        (∫ a in Ioi 0, T (σ*a)*(j (σ*a)*φ (σ*a))) := by
    intro σ
    have hσ : |σ| = 1 := by cases pos <;> norm_num [σ]
    let U (a : ℝ) := T (σ*a)*(φ (σ*a)*(w (σ*a)+j (σ*a))-σ*a)
    let S (a : ℝ) := T (σ*a)*(σ*a)
    let J (a : ℝ) := T (σ*a)*(j (σ*a)*φ (σ*a))
    have hU0 : ∫ a in Ioi 0, U a = 0 := curve_integration_by_parts_momentMean hd hp pos
    have hForm (a : ℝ) :
        curveSlope d m δ V 1 k 0 (σ*a) = (U a-J a)-k*S a := by
      have he (s : ℝ) : w s*φ s = ((1+1/(d : ℝ))*V)*g₁ m s/curveDenominator d m V s := by
        unfold w φ curveW curveTau kernelMomentMean
        by_cases hs : s = 0
        · subst s
          simp [g₁,g]
        · field_simp [(g_pos m hs).ne',(curveDenominator_pos d m s hV.le).ne']
      unfold U J S curveSlope
      change _ = _
      have h := he (σ*a)
      linear_combination -T (σ*a)*h
    have hS : IntegrableOn S (Ioi 0) := by
      have h := (integrableOn_curveWeight_power hd hp hσ 1).const_mul σ
      refine h.congr (Eventually.of_forall fun a => ?_)
      dsimp only [S,T,p,pow_one]
      ring
    have hJ : IntegrableOn J (Ioi 0) := by
      let B := 1+|δ|
      have h₁ := integrableOn_curveWeight_power hd hp hσ 1
      have h₂ := integrableOn_curveWeight_power hd hp hσ 2
      have hbar : IntegrableOn (fun a => a*T (σ*a)+B*(a^2*T (σ*a))) (Ioi 0) := by
        simp only [pow_one] at h₁
        exact h₁.add (h₂.const_mul B)
      apply hbar.mono'
      · exact (by unfold J; fun_prop : Measurable J).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with a ha
        have ha' := mem_Ioi.mp ha
        have hpos : 0 ≤ T (σ*a) := (curveWeight_pos d m δ (σ*a) hV.le).le
        have harg : σ*a = if pos then a else -a := by cases pos <;> simp [σ]
        have hj' : |j (σ*a)| ≤ 1+B*a := by
          rw [harg]
          exact curveJ_abs_le_linear pos hm ha'
        have hφ' : |φ (σ*a)| ≤ a := by
          have h := kernelMomentMean_abs_le m (σ*a)
          rwa [abs_mul,hσ,one_mul,abs_of_pos ha'] at h
        unfold J
        rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hpos]
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul hj' hφ' (abs_nonneg _) (by positivity)) hpos).trans_eq (by ring)
    have hSlope : IntegrableOn (fun a => curveSlope d m δ V 1 k 0 (σ*a)) (Ioi 0) := by
      have h := (ContinuousLinearMap.apply ℝ ℝ ((1,k,0) : CurveParameters)).integrable_comp
        (integrableOn_curveDifferential hd hp hσ)
      simpa only [Function.comp_apply,ContinuousLinearMap.apply_apply,curveDifferential_apply,p,IntegrableOn] using h
    have hU : IntegrableOn U (Ioi 0) := by
      refine ((hSlope.add hJ).add (hS.const_mul k)).congr (Eventually.of_forall fun a => ?_)
      change curveSlope d m δ V 1 k 0 (σ*a)+J a+k*S a = U a
      rw [hForm]
      ring
    simp_rw [hForm]
    change (∫ a in Ioi 0, (U-J) a-k*S a) = _
    rw [integral_sub (hU.sub hJ) (hS.const_mul k)]
    change (∫ a in Ioi 0, U a-J a)-(∫ a in Ioi 0, k*S a) = _
    rw [integral_sub hU hJ,integral_const_mul,hU0,zero_sub]
    change -(∫ a in Ioi 0, J a)-k*(∫ a in Ioi 0, S a) = _
    ring
  have hres := levelDifferential_annihilates_residual hd hm hV hL (1,0)
  have hReorder : curveReorder ((m,V),δ) ∈ curveParameterDomain d := hp
  change reorderedResidualDifferential d L ((m,V),δ) ((1,0),k) = 0 at hres
  rw [reorderedResidualDifferential_apply hd L _ _ hReorder] at hres
  change (∫ a in Ioi 0, curveSlope d m δ V 1 k 0 a)-
    L*(∫ a in Ioi 0, curveSlope d m δ V 1 k 0 (-a)) = 0 at hres
  have hplus := hh true
  have hminus := hh false
  simp only [ite_true,one_mul] at hplus
  simp only [Bool.false_eq_true,ite_false,neg_one_mul] at hminus
  rw [hplus,hminus] at hres
  change -k*((∫ a in Ioi 0, T a*a)-L*(∫ a in Ioi 0, T (-a)*(-a))) =
    (∫ a in Ioi 0, T a*(j a*φ a))-L*(∫ a in Ioi 0, T (-a)*(j (-a)*φ (-a)))
  linear_combination hres

end Chord.AnalyticKernel
