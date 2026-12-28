module

public import Chord.ChordTauCommonCoordinate
public import Chord.RatioIncreasingOrigin

@[expose] public section

/-! The finite level derivative is negative below the reference deficit. -/

open Set MeasureTheory

namespace Chord.AnalyticKernel

theorem curveSignedIntegral_tau_oriented_lt_zero {d : ℕ} (hd : 0 < d) {m V L sign : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) (1/2)) (hV : 0 < V) (hL : 0 < L)
    (hmono : let δ := chordLevelDeficit d m (V/(d : ℝ)) L
      StrictAntiOn (fun t => sign*(kernelDensity (show 0 < 1-m by linarith only [hm.2]) (1-δ) t/
        kernelDensity hm.1 δ t-L)) (Ioi 0)) :
    let δ := chordLevelDeficit d m (V/(d : ℝ)) L
    sign*curveSignedIntegral d (m,δ,V) L (curveTau d m V) < 0 := by
  intro δ
  let v := V/(d : ℝ)
  have hv : 0 < v := div_pos hV (Nat.cast_pos.mpr hd)
  have hm₁ : m < 1 := hm.2.trans (by norm_num)
  have hm' : m ∈ Ioo (0 : ℝ) 1 := ⟨hm.1,hm₁⟩
  obtain ⟨hp,hLevel⟩ := chordLevelDeficit_spec hd hm' hv hL
  have hp₀ : 1-m+(1-δ)-1 < ((d+1 : ℕ) : ℝ)*(1-m) := by
    have h := hp.1
    push_cast
    linarith only [h]
  have hn₀ : m+δ-1 < ((d+1 : ℕ) : ℝ)*m := by
    have h := hp.2
    push_cast
    linarith only [h]
  have h := common_tau_signed_integral_oriented_lt_zero hm.1 hm.2 hv hmono hp₀ hn₀ hLevel
  let τ (t : ℝ) := t/(1+v*t)
  let W := ratioWeight d v
  let P := kernelDensity (sub_pos.mpr hm₁) (1-δ)
  let N := kernelDensity hm.1 δ
  have hP := curve_tau_power_halfLine_change true (d := d) (k := 1) (δ := δ) (V := V) hm'
  have hN := curve_tau_power_halfLine_change false (d := d) (k := 1) (δ := δ) (V := V) hm'
  simp only [ite_true,one_mul,pow_one] at hP
  simp only [Bool.false_eq_true,ite_false,neg_one_mul,pow_one] at hN
  unfold curveSignedIntegral
  change sign*((∫ a in Ioi 0, curveWeight d m δ V a*curveTau d m V a)-
    L*(∫ a in Ioi 0, curveWeight d m δ V (-a)*curveTau d m V (-a))) < 0
  rw [hP,hN]
  change sign*((∫ t in Ioi 0, τ t*(W t*P t))-L*(∫ t in Ioi 0, τ t*(W t*N t))) < 0
  have hIP := common_tau_integrable hv (kernelDensity_weight_integrable (sub_pos.mpr hm₁) hv hp₀)
  have hIN := common_tau_integrable hv (kernelDensity_weight_integrable hm.1 hv hn₀)
  have hSplit (t : ℝ) : τ t*(W t*(P t-L*N t)) =
      τ t*(W t*P t)-L*(τ t*(W t*N t)) := by ring
  change sign*(∫ t in Ioi 0, τ t*(W t*(P t-L*N t))) < 0 at h
  simp_rw [hSplit] at h
  rwa [integral_sub hIP (hIN.const_mul L),integral_const_mul] at h

theorem finiteChordLevel_varianceDerivative_neg {d : ℕ} (hd : 0 < d) {m V L : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) (1/2)) (hV : 0 < V) (hL : 0 < L)
    (hδ : chordLevelDeficit d m (V/(d : ℝ)) L ≤ (2-m)/3) :
    levelDifferential d L m V (0,1) < 0 := by
  let δ := chordLevelDeficit d m (V/(d : ℝ)) L
  have hm' : m ∈ Ioo (0 : ℝ) 1 := ⟨hm.1,hm.2.trans (by norm_num)⟩
  have hv : 0 < V/(d : ℝ) := div_pos hV (Nat.cast_pos.mpr hd)
  have hp : (m,δ,V) ∈ curveParameterDomain d :=
    ⟨hm',(chordLevelDeficit_spec hd hm' hv hL).1,hV⟩
  have hPos := curveSignedIntegral_identity_pos hd hp hL.le
  have hMono := kernelDensity_ratio_strictMono_low_deficit hm.1 hm.2 hδ
  have h := curveSignedIntegral_tau_oriented_lt_zero (sign := -1) hd hm hV hL (by
    change StrictAntiOn (fun t => (-1 : ℝ)*(kernelDensity (sub_pos.mpr hm'.2) (1-δ) t/
      kernelDensity hm.1 δ t-L)) (Ioi 0)
    intro s hs t ht hst
    simpa only [neg_one_mul,neg_lt_neg_iff] using sub_lt_sub_right (hMono hs ht hst) L)
  have hτ : 0 < curveSignedIntegral d (m,δ,V) L (curveTau d m V) := by linarith only [h]
  rw [finiteChordLevel_varianceDerivative_eq hd hm' hV hL]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hτ) hPos

end Chord.AnalyticKernel
