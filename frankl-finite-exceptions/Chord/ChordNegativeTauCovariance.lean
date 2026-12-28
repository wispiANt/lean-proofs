module

public import Chord.ChordNegativeMomentMeasure
public import Chord.ChordNegativeKernelGrowth
public import Chord.ChordNegativeTauParts

@[expose] public section

/-! Convert the first centered integration by parts to the bound on
the ratio of negative-half covariances. -/

open MeasureTheory

namespace Chord.AnalyticKernel

private theorem integral_mul_centered_covariance {μ : Measure ℝ} {F : ℝ → ℝ}
    (hF : Integrable F μ) (hG : Integrable (fun a => F a*a) μ) :
    (∫ a, F a*(a-(∫ x, x ∂μ)) ∂μ) = realCovariance μ F id := by
  have he (a : ℝ) : F a*(a-(∫ x, x ∂μ)) = F a*a-(∫ x, x ∂μ)*F a := by ring
  simp_rw [he]
  rw [integral_sub hG (hF.const_mul _),integral_const_mul]
  unfold realCovariance
  simp only [id_eq,mul_comm (∫ x, x ∂μ)]

theorem negativeTauCovariance_of_parts {d : ℕ} (hd : 0 < d) {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) (κ : ℝ) :
    let ν := negativeMomentMeasure d p
    let T (a : ℝ) := curveTau d p.1 p.2.2 (-a)
    let j (a : ℝ) := curveJ p.1 p.2.1 (-a)
    let ρ := negativeRatio p.1
    let z (a : ℝ) := a-(∫ x, x ∂ν)
    let Q := ∫ a, T a*((κ+j a)*z a-ρ a) ∂ν
    (1+2/(d : ℝ))*p.2.2*realCovariance ν (fun a => (T a)^2) id =
      (2+κ)*realCovariance ν T id-Q := by
  intro ν T j ρ z Q
  let s := ∫ x, x ∂ν
  let H (a : ℝ) := curveWeight d p.1 p.2.1 p.2.2 (-a)
  let C := (1+2/(d : ℝ))*p.2.2
  let F₁ (a : ℝ) := (T a)^2*z a
  let F₂ (a : ℝ) := T a*z a
  let F₃ (a : ℝ) := T a*((κ+j a)*z a-ρ a)
  let V (a : ℝ) := C*F₁ a-(2+κ)*F₂ a+F₃ a
  have hV : ∫ a in Set.Ioi 0, H a*V a = 0 := by
    have h := negativeTauParts hd hp s
    change ∫ a in Set.Ioi 0, H a*((1+2*(1/(d : ℝ)))*p.2.2*(T a)^2*(a-s)-
      T a*((2-j a)*(a-s)+ρ a)) = 0 at h
    refine (setIntegral_congr_fun measurableSet_Ioi ?_).trans h
    intro a _
    unfold V C F₁ F₂ F₃ z s
    ring
  have hz : ∫ a, V a ∂ν = 0 := by
    rw [negativeMomentMeasure_integral hp,hV,zero_div]
  let D := NegativeMomentGrowth.constant
  let x := NegativeMomentGrowth.coordinate
  have hT := NegativeMomentGrowth.tau hd p.1 hp.2.2
  have hJ := NegativeMomentGrowth.j hp.1 p.2.1
  have hR := NegativeMomentGrowth.ratio hp.1
  have hZ : NegativeMomentGrowth z := x.sub (D s)
  have hT₂ : NegativeMomentGrowth (fun a => (T a)^2) := by simpa only [pow_two] using hT.mul hT
  have h₁ : NegativeMomentGrowth F₁ := hT₂.mul hZ
  have h₂ : NegativeMomentGrowth F₂ := hT.mul hZ
  have h₃ : NegativeMomentGrowth F₃ := hT.mul ((((D κ).add hJ).mul hZ).sub hR)
  have hi₁ := (h₁.integrable_negativeMomentMeasure hd hp).const_mul C
  have hi₂ := (h₂.integrable_negativeMomentMeasure hd hp).const_mul (2+κ)
  have hi₃ := h₃.integrable_negativeMomentMeasure hd hp
  have e₁ := integral_add (hi₁.sub hi₂) hi₃
  change (∫ a, V a ∂ν) =
    (∫ a, C*F₁ a-(2+κ)*F₂ a ∂ν)+(∫ a, F₃ a ∂ν) at e₁
  have e₂ := integral_sub hi₁ hi₂
  change (∫ a, C*F₁ a-(2+κ)*F₂ a ∂ν) =
    (∫ a, C*F₁ a ∂ν)-(∫ a, (2+κ)*F₂ a ∂ν) at e₂
  have hcov₁ : (∫ a, F₁ a ∂ν) = realCovariance ν (fun a => (T a)^2) id :=
    integral_mul_centered_covariance (hT₂.integrable_negativeMomentMeasure hd hp)
      ((hT₂.mul x).integrable_negativeMomentMeasure hd hp)
  have hcov₂ : (∫ a, F₂ a ∂ν) = realCovariance ν T id :=
    integral_mul_centered_covariance (hT.integrable_negativeMomentMeasure hd hp)
      ((hT.mul x).integrable_negativeMomentMeasure hd hp)
  rw [e₁,e₂,integral_const_mul,integral_const_mul,hcov₁,hcov₂] at hz
  change C*realCovariance ν (fun a => (T a)^2) id = (2+κ)*realCovariance ν T id-Q
  linarith only [hz]

theorem negativeTauCovariance_bound {d : ℕ} (hd : 0 < d) {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) (κ : ℝ) :
    let ν := negativeMomentMeasure d p
    let T (a : ℝ) := curveTau d p.1 p.2.2 (-a)
    let j (a : ℝ) := curveJ p.1 p.2.1 (-a)
    let ρ := negativeRatio p.1
    let z (a : ℝ) := a-(∫ x, x ∂ν)
    0 < realCovariance ν T id →
    0 ≤ (∫ a, T a*((κ+j a)*z a-ρ a) ∂ν) →
    (1+2/(d : ℝ))*(p.2.2*realCovariance ν (fun a => (T a)^2) id/realCovariance ν T id) ≤ 2+κ := by
  intro ν T j ρ z hCov hQ
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hCov).mpr
  rw [← mul_assoc]
  have h := negativeTauCovariance_of_parts hd hp κ
  linarith only [h,hQ]

end Chord.AnalyticKernel
