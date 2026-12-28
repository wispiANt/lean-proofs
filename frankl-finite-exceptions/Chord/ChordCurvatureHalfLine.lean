module

public import Chord.ChordVarianceBoundFromPointwise
public import Chord.ChordSignedMomentLinear
public import Chord.ChordAffineAverageCorrection

@[expose] public section

/-! Integrate the corrected pointwise C estimate on each half-line
to obtain the curvature moment bound. -/

open Set MeasureTheory Filter

namespace Chord.AnalyticKernel

theorem curveCurvature_halfLine {d : ℕ} (hd : 0 < d) {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) (pos : Bool) (A B E κ : ℝ)
    (hPoint : ∀ a > 0,
      let s := if pos then a else -a
      0 ≤ 2*curveW d p.1 p.2.2 s+E*s-κ+curveAffineCorrection d p A B s) :
    let σ : ℝ := if pos then 1 else -1
    let T (a : ℝ) := curveWeight d p.1 p.2.1 p.2.2 (σ*a)
    let τ (a : ℝ) := curveTau d p.1 p.2.2 (σ*a)
    0 ≤ (2*(1+1/(d : ℝ))*p.2.2)*(∫ a in Ioi 0, a*T a*τ a)+
      (σ*E)*(∫ a in Ioi 0, a^2*T a)-κ*(∫ a in Ioi 0, a*T a) := by
  intro σ T τ
  let C (a : ℝ) := a*T a*curveAffineCorrection d p A B (σ*a)
  let J := 2*(1+1/(d : ℝ))*p.2.2
  have hσ : |σ| = 1 := by cases pos <;> norm_num [σ]
  have hs (a : ℝ) : σ*a = if pos then a else -a := by cases pos <;> simp [σ]
  have h1 : IntegrableOn (fun a => a*T a) (Ioi 0) := by
    simpa only [pow_one] using integrableOn_curveWeight_power hd hp hσ 1
  have h2 : IntegrableOn (fun a => a^2*T a) (Ioi 0) :=
    integrableOn_curveWeight_power hd hp hσ 2
  have hτ : IntegrableOn (fun a => a*T a*τ a) (Ioi 0) := by
    have h := curveMomentIntegrable_tau_monomial hd hp 1 1 pos
    change IntegrableOn (fun a => T a*((σ*a)^1*(τ a)^1)) (Ioi 0) at h
    have h' := h.const_mul σ
    apply h'.congr (Eventually.of_forall fun a => ?_)
    have hσ' : σ*σ = 1 := by cases pos <;> norm_num [σ]
    change σ*(T a*((σ*a)^1*(τ a)^1)) = a*T a*τ a
    rw [pow_one,pow_one,show σ*(T a*(σ*a*τ a)) = (σ*σ)*(a*T a*τ a) by ring,hσ',one_mul]
  have hC : IntegrableOn C (Ioi 0) := curveWeightedAffineCorrection_integrable hd hp pos A B
  have hC0 : ∫ a in Ioi 0, C a = 0 := curveAffineCorrection_integral_eq_zero hd hp pos A B
  have hPos : 0 ≤ ∫ a in Ioi 0, (J*(a*T a*τ a)+(σ*E)*(a^2*T a)-κ*(a*T a))+C a := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro a ha
    have hap := mem_Ioi.mp ha
    have h := hPoint a hap
    rw [← hs a] at h
    have ht : 0 ≤ a*T a :=
      mul_nonneg hap.le (curveWeight_pos d p.1 p.2.1 (σ*a) hp.2.2.le).le
    apply (mul_nonneg ht h).trans_eq
    unfold C J curveW τ
    ring
  have h12 := (hτ.const_mul J).add (h2.const_mul (σ*E))
  have h123 := h12.sub (h1.const_mul κ)
  have e₁ := integral_add h123 hC
  change (∫ a in Ioi 0, (J*(a*T a*τ a)+(σ*E)*(a^2*T a)-κ*(a*T a))+C a) =
    (∫ a in Ioi 0, J*(a*T a*τ a)+(σ*E)*(a^2*T a)-κ*(a*T a))+(∫ a in Ioi 0, C a) at e₁
  have e₂ := integral_sub h12 (h1.const_mul κ)
  change (∫ a in Ioi 0, J*(a*T a*τ a)+(σ*E)*(a^2*T a)-κ*(a*T a)) =
    (∫ a in Ioi 0, J*(a*T a*τ a)+(σ*E)*(a^2*T a))-(∫ a in Ioi 0, κ*(a*T a)) at e₂
  have e₃ := integral_add (hτ.const_mul J) (h2.const_mul (σ*E))
  change (∫ a in Ioi 0, J*(a*T a*τ a)+(σ*E)*(a^2*T a)) =
    (∫ a in Ioi 0, J*(a*T a*τ a))+(∫ a in Ioi 0, (σ*E)*(a^2*T a)) at e₃
  rw [e₁,e₂,e₃,hC0,add_zero,integral_const_mul,integral_const_mul,integral_const_mul] at hPos
  exact hPos

end Chord.AnalyticKernel
