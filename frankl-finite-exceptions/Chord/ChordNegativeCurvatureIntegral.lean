module

public import Chord.ChordNegativeCurvatureTerms
public import Chord.ChordNegativeCurvatureCombine
public import Chord.ChordNegativeKernelGrowth
public import Chord.ChordNegativeJParts
public import Chord.ChordNegativeCenteredPolynomialParts
public import Chord.ChordIntegrationAffine

@[expose] public section

open Set MeasureTheory

namespace Chord.AnalyticKernel

private theorem NegativeCurvatureData.second_growth {d : ℕ} (hd : 0 < d)
    {p : CurveParameters} (hp : p ∈ curveParameterDomain d) (c : NegativeCurvatureData) :
    NegativeMomentGrowth (c.second d p) := by
  let D := NegativeMomentGrowth.constant
  let x := NegativeMomentGrowth.coordinate
  have hw := NegativeMomentGrowth.w hd p.1 hp.2.2
  have hj := NegativeMomentGrowth.j hp.1 p.2.1
  have hρ := NegativeMomentGrowth.ratio hp.1
  have hq := NegativeMomentGrowth.quotient hp.1
  have hY := NegativeMomentGrowth.y
  have hL := (hw.sub (D 1)).add hj
  have hF := (D c.b₀).add ((D c.b₂).mul (x.mul x))
  have hdF := (D (2*c.b₂)).mul x
  have hbase :=
    (((hF.mul hL).sub (hρ.mul hdF)).sub ((D (2-c.κ)).mul ((D (1/2)).sub hj))).sub
      ((hq.mul hq).mul (((D 3).sub ((D (3*p.2.1+2-p.1)).mul hY)).add
        ((D (p.2.1*(p.2.1+1-p.1))).mul (hY.mul hY))))
  change NegativeMomentGrowth (fun a => c.second d p a)
  simpa only [NegativeCurvatureData.second, NegativeCurvatureData.parabola, pow_two] using hbase

theorem NegativeCurvatureData.integral_identity {d : ℕ} (hd : 0 < d)
    {p : CurveParameters} (hp : p ∈ curveParameterDomain d) (c : NegativeCurvatureData) :
    let ν := negativeMomentMeasure d p
    let z (a : ℝ) := a-(∫ x, x ∂ν)
    let τ (a : ℝ) := curveTau d p.1 p.2.2 (-a)
    let j (a : ℝ) := curveJ p.1 p.2.1 (-a)
    let Q := ∫ a, τ a*((c.κ+j a)*z a-negativeRatio p.1 a) ∂ν
    ((1+1/(d : ℝ))*p.2.2)*Q =
      (∫ a, c.first d p a ∂ν)+(∫ a, z a*c.second d p a ∂ν) := by
  intro ν z τ j Q
  let s := ∫ a, a ∂ν
  let T (a : ℝ) := curveWeight d p.1 p.2.1 p.2.2 (-a)
  let C := (1+1/(d : ℝ))*p.2.2
  let w (a : ℝ) := curveW d p.1 p.2.2 (-a)
  let ρ := negativeRatio p.1
  let ρ' (a : ℝ) := 1+(1-p.1)*ρ a-negativeKernelQuotient p.1 a
  let j' := negativeJDerivative p.1 p.2.1
  let F := c.parabola
  let L (a : ℝ) := w a-1+j a
  let M (a : ℝ) := τ a*((c.κ+j a)*z a-ρ a)
  let U (a : ℝ) := w a*((c.κ+j a)*z a-ρ a)-
    (z a*((c.κ+j a)*(1-j a)+ρ a*j' a)+ρ a*(c.κ+2*j a-1-ρ' a))
  let P (a : ℝ) := z a*(F a*L a-ρ a*(2*c.b₂*a))-ρ a*F a
  let R (a : ℝ) := a*c.correction a*L a-(c.A₀+2*c.A₁*a)*ρ a
  letI : IsProbabilityMeasure ν := negativeMomentMeasure_probability hd hp
  have hU : ∫ a, U a ∂ν = 0 := by
    rw [negativeMomentMeasure_integral hp]
    exact (div_eq_zero_iff.mpr (Or.inl (negativeJParts hd hp c.κ s)))
  have hP : ∫ a, P a ∂ν = 0 := by
    rw [negativeMomentMeasure_integral hp]
    exact (div_eq_zero_iff.mpr (Or.inl (negativeCenteredPolynomialParts hd hp s c.b₀ c.b₂)))
  have hR : ∫ a, R a ∂ν = 0 := by
    rw [negativeMomentMeasure_integral hp]
    have h := curve_integration_by_parts_affine hd hp false (-c.A₀) c.A₁
    simp only [Bool.false_eq_true,ite_false,neg_one_mul] at h
    have he (a : ℝ) (_ha : a ∈ Ioi 0) :
        T a*R a = curveIntegrationByPartsIntegrand d p.1 p.2.1 p.2.2
          (fun t => t*(-c.A₀+c.A₁*t)) (fun t => -c.A₀+2*c.A₁*t) (-a) := by
      unfold R L NegativeCurvatureData.correction curveIntegrationByPartsIntegrand
      change T a*(a*(c.A₀+c.A₁*a)*(w a-1+j a)-(c.A₀+2*c.A₁*a)*ρ a) =
        T a*((-a)*(-c.A₀+c.A₁*(-a))*(w a-1+j a)-
          kernelRatio p.1 (-a)*(-c.A₀+2*c.A₁*(-a)))
      rw [show kernelRatio p.1 (-a) = -ρ a from (neg_neg _).symm]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi he,h,zero_div]
  let D := NegativeMomentGrowth.constant
  let x := NegativeMomentGrowth.coordinate
  have hz : NegativeMomentGrowth z := x.sub (D s)
  have hw := NegativeMomentGrowth.w hd p.1 hp.2.2
  have hj := NegativeMomentGrowth.j hp.1 p.2.1
  have hρ := NegativeMomentGrowth.ratio hp.1
  have hq := NegativeMomentGrowth.quotient hp.1
  have hρ' : NegativeMomentGrowth ρ' := ((D 1).add ((D (1-p.1)).mul hρ)).sub hq
  have hj' := NegativeMomentGrowth.ratio_mul_jDerivative hp.1 p.2.1
  have hL : NegativeMomentGrowth L := (hw.sub (D 1)).add hj
  have hF : NegativeMomentGrowth F := by
    change NegativeMomentGrowth (fun a => c.b₀+c.b₂*a^2)
    simpa only [pow_two] using
      (D c.b₀).add ((D c.b₂).mul (x.mul x))
  have hdF : NegativeMomentGrowth (fun a => 2*c.b₂*a) := (D (2*c.b₂)).mul x
  have hφ : NegativeMomentGrowth (fun a => (c.κ+j a)*z a-ρ a) :=
    (((D c.κ).add hj).mul hz).sub hρ
  have hM : NegativeMomentGrowth M := (NegativeMomentGrowth.tau hd p.1 hp.2.2).mul hφ
  have hU' : NegativeMomentGrowth U :=
    (hw.mul hφ).sub ((hz.mul ((((D c.κ).add hj).mul ((D 1).sub hj)).add hj')).add
      (hρ.mul ((((D c.κ).add ((D 2).mul hj)).sub (D 1)).sub hρ')))
  have hP' : NegativeMomentGrowth P := (hz.mul ((hF.mul hL).sub (hρ.mul hdF))).sub (hρ.mul hF)
  have hR' : NegativeMomentGrowth R :=
    ((x.mul ((D c.A₀).add ((D c.A₁).mul x))).mul hL).sub
      (((D c.A₀).add ((D (2*c.A₁)).mul x)).mul hρ)
  have hK₁' : NegativeMomentGrowth (c.first d p) :=
    ((((D c.κ).add ((D 2).mul hj)).sub (D 1)).mul hρ).sub (hρ.mul hρ') |>.add
      ((x.mul ((D c.A₀).add ((D c.A₁).mul x))).mul hL) |>.sub
      ((((D c.A₀).add ((D (2*c.A₁)).mul x)).add hF).mul hρ)
  have hK₂' := c.second_growth hd hp
  have hz0 : ∫ a, z a ∂ν = 0 := by
    change (∫ a, a-s ∂ν) = 0
    rw [integral_sub (x.integrable_negativeMomentMeasure hd hp) (integrable_const s)]
    simp [s,ν]
  have he : ∀ᵐ a ∂ν, C*M a+(-U a)+(P a+R a) =
      c.first d p a+z a*c.second d p a+(1+c.κ/2)*z a := by
    filter_upwards [negativeMomentMeasure_ae_pos d p] with a ha
    have h := negativeCurvature_parts_rearrange (m := p.1) (δ := p.2.1)
      (c := s) (κ := c.κ) (A₀ := c.A₀) (A₁ := c.A₁) (b₀ := c.b₀)
      (b₂ := c.b₂) (w := w a) (mem_Ioi.mp ha)
    dsimp only at h
    change w a*((c.κ+j a)*z a-ρ a)-U a+P a+R a =
      c.first d p a+z a*c.second d p a+(1+c.κ/2)*z a at h
    have hwτ : w a = C*τ a := rfl
    rw [hwτ] at h
    unfold M
    linarith only [h]
  exact Chord.curvature_Q_from_integral_parts
    (hM.integrable_negativeMomentMeasure hd hp)
    (hU'.neg.integrable_negativeMomentMeasure hd hp)
    ((hP'.add hR').integrable_negativeMomentMeasure hd hp)
    (hK₁'.integrable_negativeMomentMeasure hd hp)
    ((hz.mul hK₂').integrable_negativeMomentMeasure hd hp)
    (hz.integrable_negativeMomentMeasure hd hp) hz0
    (by rw [integral_neg,hU,neg_zero])
    (by rw [integral_add (hP'.integrable_negativeMomentMeasure hd hp)
      (hR'.integrable_negativeMomentMeasure hd hp),hP,hR,add_zero]) he


theorem NegativeCurvatureData.moment_nonneg {d : ℕ} (hd : 0 < d)
    {p : CurveParameters} (hp : p ∈ curveParameterDomain d) (c : NegativeCurvatureData)
    (h₁ : ∀ a ∈ Ioi (0 : ℝ), 0 ≤ c.first d p a)
    (h₂ : MonotoneOn (c.second d p) (Ioi (0 : ℝ))) :
    let ν := negativeMomentMeasure d p
    let z (a : ℝ) := a-(∫ x, x ∂ν)
    let τ (a : ℝ) := curveTau d p.1 p.2.2 (-a)
    let j (a : ℝ) := curveJ p.1 p.2.1 (-a)
    0 ≤ ∫ a, τ a*((c.κ+j a)*z a-negativeRatio p.1 a) ∂ν := by
  intro ν z τ j
  letI : IsProbabilityMeasure ν := negativeMomentMeasure_probability hd hp
  have hW : 0 < ((1+1/(d : ℝ))*p.2.2) := by
    exact mul_pos (by positivity) hp.2.2
  let hX := NegativeMomentGrowth.coordinate
  have hG := c.second_growth hd hp
  exact Chord.curvature_covariance_nonneg measurableSet_Ioi
    (negativeMomentMeasure_ae_pos d p) h₁ h₂
    (hG.integrable_negativeMomentMeasure hd hp)
    (hX.integrable_negativeMomentMeasure hd hp)
    ((hX.mul hG).integrable_negativeMomentMeasure hd hp) hW (c.integral_identity hd hp)

end Chord.AnalyticKernel
