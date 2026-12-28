module

public import Chord.ChordCurvatureHalfLine

@[expose] public section

/-! Signed curvature estimate from the corrected bounds on both half-lines. -/

open Set MeasureTheory

namespace Chord.AnalyticKernel

theorem curveCurvature_signed_bound {d : ℕ} (hd : 0 < d) {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) {L E κ : ℝ} (hL : 0 ≤ L)
    (A B : Bool → ℝ)
    (hPoint : ∀ (pos : Bool) (a : ℝ), 0 < a →
      let s := if pos then a else -a
      0 ≤ 2*curveW d p.1 p.2.2 s+E*s-κ+curveAffineCorrection d p (A pos) (B pos) s) :
    let τ := curveTau d p.1 p.2.2
    let J := curveSignedIntegral d p L id
    let R := curveSignedIntegral d p L (fun s => s^2)
    let S := curveSignedIntegral d p L (fun s => s*τ s)
    2+κ ≤ (E*R+2*(1+1/(d : ℝ))*p.2.2*S+2*J)/J := by
  intro τ J R S
  have hPos := curveCurvature_halfLine hd hp true (A true) (B true) E κ (hPoint true)
  have hNeg := curveCurvature_halfLine hd hp false (A false) (B false) E κ (hPoint false)
  have hSum := add_nonneg hPos (mul_nonneg hL hNeg)
  simp only [ite_true, one_mul, Bool.false_eq_true, ite_false, neg_one_mul] at hSum
  let T := curveWeight d p.1 p.2.1 p.2.2
  have hj : J = (∫ a in Ioi 0, a*T a)+L*(∫ a in Ioi 0, a*T (-a)) := by
    change (∫ a in Ioi 0, T a*a)-L*(∫ a in Ioi 0, T (-a)*(-a)) = _
    rw [setIntegral_congr_fun measurableSet_Ioi (fun a _ => mul_comm (T a) a)]
    have he (a : ℝ) (_ha : a ∈ Ioi (0 : ℝ)) : T (-a)*(-a) = -(a*T (-a)) := by ring
    rw [setIntegral_congr_fun measurableSet_Ioi he,integral_neg]
    ring
  have hr : R = (∫ a in Ioi 0, a^2*T a)-L*(∫ a in Ioi 0, a^2*T (-a)) := by
    change (∫ a in Ioi 0, T a*a^2)-L*(∫ a in Ioi 0, T (-a)*(-a)^2) = _
    rw [setIntegral_congr_fun measurableSet_Ioi (fun a _ => mul_comm (T a) (a^2))]
    have he (a : ℝ) (_ha : a ∈ Ioi (0 : ℝ)) : T (-a)*(-a)^2 = a^2*T (-a) := by ring
    rw [setIntegral_congr_fun measurableSet_Ioi he]
  have hs : S = (∫ a in Ioi 0, a*T a*τ a)+L*(∫ a in Ioi 0, a*T (-a)*τ (-a)) := by
    change (∫ a in Ioi 0, T a*(a*τ a))-L*(∫ a in Ioi 0, T (-a)*((-a)*τ (-a))) = _
    have h₁ (a : ℝ) (_ha : a ∈ Ioi (0 : ℝ)) : T a*(a*τ a) = a*T a*τ a := by ring
    have h₂ (a : ℝ) (_ha : a ∈ Ioi (0 : ℝ)) : T (-a)*((-a)*τ (-a)) = -(a*T (-a)*τ (-a)) := by ring
    rw [setIntegral_congr_fun measurableSet_Ioi h₁,setIntegral_congr_fun measurableSet_Ioi h₂,integral_neg]
    ring
  have hJ : 0 < J := curveSignedIntegral_identity_pos hd hp hL
  apply (le_div_iff₀ hJ).mpr
  rw [hj,hr,hs]
  change 0 ≤ (2*(1+1/(d : ℝ))*p.2.2)*(∫ a in Ioi 0, a*T a*τ a)+
      E*(∫ a in Ioi 0, a^2*T a)-κ*(∫ a in Ioi 0, a*T a)+
      L*((2*(1+1/(d : ℝ))*p.2.2)*(∫ a in Ioi 0, a*T (-a)*τ (-a))+
        (-E)*(∫ a in Ioi 0, a^2*T (-a))-κ*(∫ a in Ioi 0, a*T (-a))) at hSum
  linarith only [hSum]

end Chord.AnalyticKernel
