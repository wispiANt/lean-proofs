module

public import Chord.ChordCurvatureSignedBound
public import Chord.ChordFiniteCurvatureCovariance
public import Chord.ChordNegativeCurvatureIntegral
public import Chord.ChordNegativeTauCovariance
public import Chord.ChordReciprocalCurvatureCriterion

@[expose] public section

open Set MeasureTheory

namespace Chord.AnalyticKernel

theorem finiteChordLevel_curvature_nonneg_of_pointwise {d : ℕ} (hd : 0 < d)
    {m V L : ℝ} (hm : m ∈ Ioo (0 : ℝ) (1/2)) (hV : 0 < V) (hL : 0 < L)
    (hD : 0 < levelDifferential d L m V (0,1)) (c : NegativeCurvatureData)
    (A B : Bool → ℝ)
    (hC : let δ := chordLevelDeficit d m (V/(d : ℝ)) L
      let p : CurveParameters := (m,δ,V)
      let E := V*levelDifferential d L m V (0,1)
      ∀ (pos : Bool) (a : ℝ), 0 < a →
        let s := if pos then a else -a
        0 ≤ 2*curveW d m V s+E*s-c.κ+curveAffineCorrection d p (A pos) (B pos) s)
    (h₁ : let δ := chordLevelDeficit d m (V/(d : ℝ)) L
      ∀ a ∈ Ioi (0 : ℝ), 0 ≤ c.first d (m,δ,V) a)
    (h₂ : let δ := chordLevelDeficit d m (V/(d : ℝ)) L
      MonotoneOn (c.second d (m,δ,V)) (Ioi (0 : ℝ))) :
    0 ≤ V^2*deriv (fun v => levelDifferential d L m v (0,1)) V+
      2*V*levelDifferential d L m V (0,1) := by
  let δ := chordLevelDeficit d m (V/(d : ℝ)) L
  let p : CurveParameters := (m,δ,V)
  let τ := curveTau d m V
  let D := levelDifferential d L m V (0,1)
  let J := curveSignedIntegral d p L id
  have hm' : m ∈ Ioo (0 : ℝ) 1 := ⟨hm.1,hm.2.trans (by norm_num)⟩
  have hv := div_pos hV (Nat.cast_pos.mpr hd)
  obtain ⟨hδ,hLevel⟩ := chordLevelDeficit_spec hd hm' hv hL
  have hp : p ∈ curveParameterDomain d := ⟨hm',hδ,hV⟩
  have hJ : 0 < J := curveSignedIntegral_identity_pos hd hp hL.le
  have hSlope := finiteChordLevel_varianceDerivative_eq hd hm' hV hL
  change D = -(1+1/(d : ℝ))*curveSignedIntegral d p L τ/J at hSlope
  have hSign : curveSignedIntegral d p L τ ≤ 0 := by
    have h' : 0 < -(1+1/(d : ℝ))*curveSignedIntegral d p L τ/J := by
      rw [← hSlope]
      exact hD
    have h := (div_pos_iff_of_pos_right hJ).mp h'
    have hC₀ : (0 : ℝ) < 1+1/(d : ℝ) := by positivity
    have hprod := (neg_pos.mp (by simpa only [neg_mul] using h)).le
    exact nonpos_of_mul_nonpos_right hprod hC₀
  obtain ⟨hCov,hMoment⟩ := curveSignedIntegral_tau_second_lower hd hp hm.2 hLevel hSign
  have hQ := c.moment_nonneg hd hp h₁ h₂
  have hK := negativeTauCovariance_bound hd hp c.κ hCov hQ
  have hBound := curveCurvature_signed_bound hd hp hL.le A B hC
  exact finiteChordLevel_curvature_nonneg_of_moments hd hm' hV hL hD hK hBound hMoment

end Chord.AnalyticKernel
