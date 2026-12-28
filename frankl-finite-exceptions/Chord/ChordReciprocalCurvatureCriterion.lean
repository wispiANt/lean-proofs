module

public import Chord.ChordVarianceCurvatureFormula
public import Chord.ChordCurvatureComparisonAlgebra
public import Chord.ChordLowDeficitVarianceSign

@[expose] public section

/-! The analytic assembly of reciprocal-variance curvature from
the two certified moment bounds. -/

open Set

namespace Chord.AnalyticKernel

theorem finiteChordLevel_curvature_nonneg_of_moments {d : ℕ} (hd : 0 < d) {m V L : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (hV : 0 < V) (hL : 0 < L)
    (hD : 0 < levelDifferential d L m V (0,1)) {κ K : ℝ}
    (hK : (1+2/(d : ℝ))*K ≤ κ)
    (hC : let δ := chordLevelDeficit d m (V/(d : ℝ)) L
      let p : CurveParameters := (m,δ,V)
      let D := levelDifferential d L m V (0,1)
      let τ := curveTau d m V
      let A := curveSignedIntegral d p L id
      let R := curveSignedIntegral d p L (fun s => s^2)
      let S := curveSignedIntegral d p L (fun s => s*τ s)
      κ ≤ (V*D*R+2*(1+1/(d : ℝ))*V*S+2*A)/A)
    (hQ : let δ := chordLevelDeficit d m (V/(d : ℝ)) L
      let p : CurveParameters := (m,δ,V)
      let τ := curveTau d m V
      K*curveSignedIntegral d p L τ ≤ V*curveSignedIntegral d p L (fun s => (τ s)^2)) :
    V^2*deriv (fun v => levelDifferential d L m v (0,1)) V+
      2*V*levelDifferential d L m V (0,1) ≥ 0 := by
  let δ := chordLevelDeficit d m (V/(d : ℝ)) L
  let p : CurveParameters := (m,δ,V)
  let D := levelDifferential d L m V (0,1)
  let τ := curveTau d m V
  let A := curveSignedIntegral d p L id
  let R := curveSignedIntegral d p L (fun s => s^2)
  let S := curveSignedIntegral d p L (fun s => s*τ s)
  let Q := curveSignedIntegral d p L (fun s => (τ s)^2)
  let B := curveSignedIntegral d p L τ
  let k := (V*D*R+2*(1+1/(d : ℝ))*V*S+2*A)/A
  have hv : 0 < V/(d : ℝ) := div_pos hV (Nat.cast_pos.mpr hd)
  have hp : p ∈ curveParameterDomain d := ⟨hm,(chordLevelDeficit_spec hd hm hv hL).1,hV⟩
  have hA : 0 < A := curveSignedIntegral_identity_pos hd hp hL.le
  have hE : V*D = -(1+1/(d : ℝ))*V*B/A := by
    have h := finiteChordLevel_varianceDerivative_eq hd hm hV hL
    change D = -(1+1/(d : ℝ))*B/A at h
    rw [h]
    ring
  have hSecond := finiteChordLevel_weightedVarianceCurvature_eq hd hm hV hL
  change V^2*deriv (fun v => levelDifferential d L m v (0,1)) V+2*V*D =
      V*D*(V*D*R+2*(1+1/(d : ℝ))*V*S+2*A)/A+
      (1+1/(d : ℝ))*(1+2/(d : ℝ))*V^2*Q/A at hSecond
  have hSecond' : V^2*deriv (fun v => levelDifferential d L m v (0,1)) V+2*(V*D) =
      V*D*k+(1+1/(d : ℝ))*(1+2*(1/(d : ℝ)))*V^2*Q/A := by
    rw [show 2*(V*D) = 2*V*D by ring,hSecond]
    unfold k
    ring
  have hH : (1+2*(1/(d : ℝ)))*K ≤ κ := by
    convert hK using 1 <;> ring
  have h := chord_weighted_derivative_nonneg (h := 1/(d : ℝ))
    (by positivity) hV hA hD hE hSecond' hH hC hQ
  simpa only [mul_assoc] using h

end Chord.AnalyticKernel
