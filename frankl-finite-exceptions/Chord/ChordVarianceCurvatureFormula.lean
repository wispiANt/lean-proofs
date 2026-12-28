module

public import Chord.ChordLevelVarianceSecondFormula
public import Chord.ChordSignedMomentLinear

@[expose] public section

/-! Exact positive-weight form of the reciprocal-variance curvature
formula. The final term uses the signed second τ moment. -/

open Set MeasureTheory

namespace Chord.AnalyticKernel

theorem finiteChordLevel_weightedVarianceCurvature_eq {d : ℕ} (hd : 0 < d) {m V L : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (hV : 0 < V) (hL : 0 < L) :
    let δ := chordLevelDeficit d m (V/(d : ℝ)) L
    let p : CurveParameters := (m,δ,V)
    let D := levelDifferential d L m V (0,1)
    let τ := curveTau d m V
    let C : ℝ := 1+1/(d : ℝ)
    let A := curveSignedIntegral d p L id
    let R := curveSignedIntegral d p L (fun s => s^2)
    let S := curveSignedIntegral d p L (fun s => s*τ s)
    let Q := curveSignedIntegral d p L (fun s => (τ s)^2)
    V^2*deriv (fun v => levelDifferential d L m v (0,1)) V + 2*V*D =
      V*D*(V*D*R+2*C*V*S+2*A)/A+
        C*(1+2/(d : ℝ))*V^2*Q/A := by
  intro δ p D τ C A R S Q
  let T := curveWeight d m δ V
  let U := curveSlope d m δ V 0 D 1
  have hv : 0 < V/(d : ℝ) := div_pos hV (Nat.cast_pos.mpr hd)
  have hp : p ∈ curveParameterDomain d := ⟨hm,(chordLevelDeficit_spec hd hm hv hL).1,hV⟩
  have hA : 0 < A := curveSignedIntegral_identity_pos hd hp hL.le
  have hR : CurveMomentIntegrable d p (fun s => s^2) := by
    simpa only [pow_zero,mul_one] using curveMomentIntegrable_tau_monomial hd hp 2 0
  have hS : CurveMomentIntegrable d p (fun s => s*τ s) := by
    simpa only [pow_one] using curveMomentIntegrable_tau_monomial hd hp 1 1
  have hQ : CurveMomentIntegrable d p (fun s => (τ s)^2) := by
    simpa only [pow_zero,one_mul] using curveMomentIntegrable_tau_monomial hd hp 0 2
  have hU (s : ℝ) : U s = T s*(-D*s-C*τ s) := by
    unfold U T τ C curveSlope curveTau
    ring
  have hArg : signedHalfFunction (fun s => s*U s) L = -D*R-C*S := by
    have he (s : ℝ) : s*U s = T s*((-D)*s^2+(-C)*(s*τ s)) := by rw [hU]; ring
    unfold signedHalfFunction
    simp_rw [he]
    change curveSignedIntegral d p L (fun s => (-D)*s^2+(-C)*(s*τ s)) = _
    rw [curveSignedIntegral_add L (hR.smul (-D)) (hS.smul (-C)),
      curveSignedIntegral_smul,curveSignedIntegral_smul]
    change (-D)*R+(-C)*S = _
    ring
  have hTau : signedHalfFunction (fun s => τ s*U s-(1/(d : ℝ))*(τ s)^2*T s) L =
      -D*S-(1+2/(d : ℝ))*Q := by
    have he (s : ℝ) : τ s*U s-(1/(d : ℝ))*(τ s)^2*T s =
        T s*((-D)*(s*τ s)+(-(1+2/(d : ℝ)))*(τ s)^2) := by
      rw [hU]
      unfold C
      ring
    unfold signedHalfFunction
    simp_rw [he]
    change curveSignedIntegral d p L (fun s => (-D)*(s*τ s)+(-(1+2/(d : ℝ)))*(τ s)^2) = _
    rw [curveSignedIntegral_add L (hS.smul (-D)) (hQ.smul (-(1+2/(d : ℝ)))),
      curveSignedIntegral_smul,curveSignedIntegral_smul]
    change (-D)*S+(-(1+2/(d : ℝ)))*Q = _
    ring
  have h := (hasDerivAt_finiteChordLevel_varianceSlope hd hm hV hL).deriv
  change deriv (fun v => levelDifferential d L m v (0,1)) V =
    (-C*signedHalfFunction (fun s => τ s*U s-(1/(d : ℝ))*(τ s)^2*T s) L-
      D*signedHalfFunction (fun s => s*U s) L)/A at h
  rw [h,hArg,hTau]
  field_simp [hA.ne']
  ring

end Chord.AnalyticKernel
