module

public import Chord.KBoxRange
public import Chord.ECBoxFull
public import Chord.ChordNegativeCurvatureDeriv

@[expose] public section

/-! The two curvature estimates in the form used by Lemma 10, for the refined multipliers. -/

open Set

namespace Chord.AnalyticKernel.MeanBox

/-- K₁ is affine and K₂ concave in δ when V follows its lower bound, and both increase with V. -/
theorem k_nonneg {a m δ V p : ℝ} (ha : 0 < a) (hm : m ∈ Ioc 0 (1/2)) (hp : 0 ≤ p) (hcap : p ≤ chordRangeVarianceCap m)
    (hδ : δ ∈ Icc ((2-m)/3) (28/25)) (hV : lowerEOriginVariance m δ ≤ V) :
    0 ≤ K₁v m δ V p a ∧ 0 ≤ K₂v m δ V p a := by
  have h₀ := k_edges ha hm hp hcap false
  have h₁ := k_edges ha hm hp hcap true
  have hd : 0 < 28/25-(2-m)/3 := by linarith [hm.1]
  have hu := sub_nonneg.mpr hδ.2
  have hl := sub_nonneg.mpr hδ.1
  have hS := slope_nonneg ha ⟨hm.1.le,hm.2⟩
  have hg := grow_pos ha (m*a)
  have hra := ratio_pos ha (m*a)
  have hk := excess_nonneg' ha (m*a)
  have hY := Y_pos ha
  have hm₀ := hm.1; have hm₁ := hm.2
  unfold K₁v K₂v at *
  generalize grow a (m*a) = g at *
  generalize ratio a (m*a) = ra at *
  generalize excess a (m*a) = k at *
  have hs : 0 ≤ g/(1+p*g) := by positivity
  have A0 : 0 ≤ kA₀ m := by unfold kA₀; linarith
  have A1 : 0 ≤ kA₁ m := by unfold kA₁; linarith
  have B0 : 0 ≤ kb₀ m := by unfold kb₀; linarith
  have B2 : 0 ≤ kb₂ m := by unfold kb₂; linarith
  have hV' := sub_nonneg.mpr hV
  constructor
  · suffices h : 0 ≤ K₁r m δ (lowerEOriginVariance m δ) p a ra k g by
      have : 0 ≤ (kA₀ m+a*kA₁ m)*((V-lowerEOriginVariance m δ)*(g/(1+p*g))) := by positivity
      unfold K₁r at h ⊢; linarith
    refine nonneg_of_mul_nonneg_right (a := 28/25-(2-m)/3) ?_ hd
    refine (add_nonneg (mul_nonneg hu h₀.1) (mul_nonneg hl h₁.1)).trans_eq ?_
    simp only [edge,Bool.false_eq_true,ite_true,ite_false]
    unfold K₁r lowerEOriginVariance; ring
  · suffices h : 0 ≤ K₂r m δ (lowerEOriginVariance m δ) p a ra k g by
      have h₂ : 0 ≤ 2*(a*kb₂ m*((V-lowerEOriginVariance m δ)*(g/(1+p*g)))) := by positivity
      have h₃ : 0 ≤ (kb₀ m+kb₂ m*a^2)*((V-lowerEOriginVariance m δ)*(g/(1+p*g))/(a*ra)/(1+p*g)) := by positivity
      have e : V*(g/(1+p*g))/(a*ra)/(1+p*g) = (V-lowerEOriginVariance m δ)*(g/(1+p*g))/(a*ra)/(1+p*g)+
        lowerEOriginVariance m δ*(g/(1+p*g))/(a*ra)/(1+p*g) := by ring
      unfold K₂r at h ⊢; rw [e]; linarith
    refine nonneg_of_mul_nonneg_right (a := 28/25-(2-m)/3) ?_ hd
    have hC : 0 ≤ (28/25-(2-m)/3)*((δ-(2-m)/3)*(28/25-δ))*
        (2*(a/Y a*(2*((1/2-k)/a)-m*ra))*(a*ra+k)*(Y a)^2+2*Real.exp (-a)*(a*ra+k)^2*Y a) := by
      have := Real.exp_pos (-a); positivity
    refine (add_nonneg (add_nonneg (mul_nonneg hu h₀.2) (mul_nonneg hl h₁.2)) hC).trans_eq ?_
    simp only [edge,Bool.false_eq_true,ite_true,ite_false]
    unfold K₂r kH lowerEOriginVariance
    generalize a/Y a*(2*((1/2-k)/a)-m*ra) = X
    generalize g/(1+p*g) = w
    simp only [div_eq_mul_inv]
    generalize (a*ra)⁻¹ = z
    generalize (1+p*g)⁻¹ = z'
    ring

/-- the variables of the curvature integrals at tilt ma -/
theorem negative_eq {a : ℝ} (m : ℝ) (ha : 0 < a) :
    negativeRatio m a = a*ratio a (m*a) ∧ negativeKernelQuotient m a = a*ratio a (m*a)+excess a (m*a) ∧
      -integrand m (-a) = grow a (m*a)/(a*ratio a (m*a)) := by
  have hY := Y_pos ha
  have hr := ratio_pos ha (m*a)
  have hN := (N₀_pos ha (m*a)).ne'
  have h := kernelRatio_eq false m ha
  simp only [tilt,Bool.false_eq_true,ite_false] at h
  have h₁ : negativeRatio m a = a*ratio a (m*a) := by unfold negativeRatio; rw [h]; ring
  refine ⟨h₁,?_,?_⟩
  · unfold negativeKernelQuotient
    rw [h₁,excess,damp,show 1-Real.exp (-a) = Y a from rfl,show Real.exp (-a) = 1-Y a by unfold Y; ring]
    have := hY.ne'; field_simp; ring
  · have e : -integrand m (-a) = Real.exp (m*a)*Y a := by
      unfold integrand Y; rw [show -m * -a = m*a by ring]; ring
    rw [e]; unfold grow ratio; have := hY.ne'; field_simp

theorem curvature_refined {d : ℕ} {m δ V a : ℝ} (ha : 0 < a) (hm : m ∈ Ioo 0 (1/2))
    (hδ : δ ∈ Icc ((2-m)/3) (28/25)) (hV₀ : 0 ≤ V) (hV : lowerEOriginVariance m δ ≤ V)
    (hcap : V/(d : ℝ) ≤ chordRangeVarianceCap m) :
    0 ≤ (NegativeCurvatureData.refined m).first d (m,δ,V) a ∧
      0 ≤ (NegativeCurvatureData.refined m).secondSlope d (m,δ,V) a := by
  have hV' : lowerEOriginVariance m δ ≤ (1+1/(d : ℝ))*V := by
    have : 0 ≤ 1/(d : ℝ)*V := by positivity
    linarith
  obtain ⟨h₁,h₂⟩ := k_nonneg ha ⟨hm.1,hm.2.le⟩ (by positivity : 0 ≤ V/(d : ℝ)) hcap hδ hV'
  obtain ⟨e₁,e₂,e₃⟩ := negative_eq m ha
  obtain ⟨hJ,hW,-,-,-⟩ := curve_eq false (d := d) (m := m) (δ := δ) (V := V) ha
  have hg : curveDenominator d m V (-a) = 1+V/(d : ℝ)*grow a (m*a) := by
    have h := g_eq false m a
    simp only [tilt,Bool.false_eq_true,ite_false] at h
    unfold curveDenominator; rw [h]; rfl
  simp only [tilt,Bool.false_eq_true,ite_false] at hJ hW
  have hr := (ratio_pos ha (m*a)).ne'
  have hY := (Y_pos ha).ne'
  have hD : 1+V/(d : ℝ)*grow a (m*a) ≠ 0 := by have := grow_pos ha (m*a); positivity
  have hYe : 1-Real.exp (-a) = Y a := rfl
  unfold K₁v at h₁; unfold K₂v at h₂
  constructor
  · refine (mul_nonneg ha.le h₁).trans_eq ?_
    unfold NegativeCurvatureData.first; dsimp only
    rw [e₁,e₂,hJ,hW]
    unfold K₁r kκ kA₀ kA₁ kb₀ kb₂
    simp only [NegativeCurvatureData.refined,NegativeCurvatureData.correction,NegativeCurvatureData.parabola]
    ring
  · refine h₂.trans_eq ?_
    unfold NegativeCurvatureData.secondSlope negativeJDerivative; dsimp only
    rw [e₁,e₂,e₃,hJ,hW,hg,hYe]
    have hE : Real.exp (-a) = 1-Y a := by unfold Y; ring
    unfold K₂r kH kκ kb₀ kb₂
    simp only [NegativeCurvatureData.refined,NegativeCurvatureData.parabola]
    rw [hE]
    generalize 1+V/(d : ℝ)*grow a (m*a) = D at hD
    generalize grow a (m*a) = g
    generalize ratio a (m*a) = ra at hr
    generalize excess a (m*a) = k
    generalize Y a = y at hY
    generalize 1/(d : ℝ) = q
    have ha' := ha.ne'
    field_simp
    ring

end Chord.AnalyticKernel.MeanBox
