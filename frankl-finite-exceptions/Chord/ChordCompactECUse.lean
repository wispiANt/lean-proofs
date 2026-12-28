module

public import Chord.ChordCompactKernelInputs
public import Chord.KernelECCompactCertificates

@[expose] public section

/-! Apply a compact E or C numerator certificate on either side of
the finite kernel, using the lower variance and the upper cap. -/

namespace Chord.AnalyticKernel

theorem compact_finite_scaledW_lower {d : ℕ} {m V s R q K ν V₀ : ℝ}
    (hR : 0 < R) (hq : 0 < q) (hν : 0 ≤ ν) (hV₀ : 0 ≤ V₀) (hV : V₀ ≤ V)
    (hcap : V/(d : ℝ) ≤ ν) (hK : K = R*q*g m s) :
    0 < R*q+ν*K ∧ V₀*K/(R*q+ν*K) ≤ curveW d m V s := by
  have hV' := hV₀.trans hV
  have hg := g_nonneg m s
  have hD : 0 < R*q+ν*K := by
    rw [hK]
    positivity
  have hN : curveDenominator d m V s ≤ 1+ν*g m s := by
    unfold curveDenominator
    exact add_le_add_right (mul_le_mul_of_nonneg_right hcap hg) 1
  have hscale : V ≤ (1+1/(d : ℝ))*V :=
    le_mul_of_one_le_left hV' (le_add_of_nonneg_right (by positivity))
  refine ⟨hD,?_⟩
  rw [hK,show R*q+ν*(R*q*g m s)=(R*q)*(1+ν*g m s) by ring,
    show V₀*(R*q*g m s)=(R*q)*(V₀*g m s) by ring,
    mul_div_mul_left _ _ (mul_pos hR hq).ne']
  unfold curveW curveTau
  rw [← mul_div_assoc]
  exact (div_le_div_of_nonneg_left (mul_nonneg hV₀ hg)
      (curveDenominator_pos d m s hV') hN).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hV.trans hscale) hg)
      (curveDenominator_pos d m s hV').le)

theorem compact_finiteE_pointwise {d : ℕ} (pos : Bool)
    {a m δ V K ν V₀ A B E sign : ℝ} (ha : 0 < a) (hm : m < 1)
    (hν : 0 ≤ ν) (hV₀ : 0 ≤ V₀) (hV : V₀ ≤ V) (hcap : V/(d : ℝ) ≤ ν)
    (hA : 0 ≤ A) :
    let s := if pos then a else -a
    let q := Real.exp (-(lowerEOriginMean pos m*a))
    K = (1-m)*q*g m s →
    0 ≤ compactENumerator a (1-Real.exp (-a)) K q (1-m) ν V₀ A B
      (lowerEOriginMean pos δ) (if pos then sign else -sign) (sign*E) →
    0 ≤ sign*((curveJ m δ s-1/2)/s-E)+
      A*(curveW d m V s-(1-curveJ m δ s+kernelRatio m s/s))-B*|kernelRatio m s| := by
  intro s q hK hN
  have ⟨_,hY,hρ,hρs,hj⟩ := compact_kernel_inputs pos (δ := δ) ha hm hK
  have ⟨hD,hw⟩ := compact_finite_scaledW_lower (sub_pos.mpr hm) (Real.exp_pos _)
    hν hV₀ hV hcap hK
  have h := compactE_integrand_nonneg_of_numerator ha hY (sub_pos.mpr hm) hD hA hw hN
  rw [hρ,hρs,hj]
  have he (z : ℝ) : sign*(z/s-E) = (if pos then sign else -sign)*z/a-sign*E := by
    cases pos <;> simp only [s,ite_true,Bool.false_eq_true,ite_false,div_neg] <;> ring
  rw [he]
  simpa only [mul_div_assoc] using h

theorem compact_finiteC_pointwise {d : ℕ} (pos : Bool)
    {a m δ V K ν V₀ A B E κ : ℝ} (ha : 0 < a) (hm : m < 1)
    (hν : 0 ≤ ν) (hV₀ : 0 ≤ V₀) (hV : V₀ ≤ V) (hcap : V/(d : ℝ) ≤ ν)
    (hA : 0 ≤ A) :
    let s := if pos then a else -a
    let q := Real.exp (-(lowerEOriginMean pos m*a))
    K = (1-m)*q*g m s →
    0 ≤ compactCNumerator a (1-Real.exp (-a)) K q (1-m) ν V₀ A B
      (lowerEOriginMean pos δ) E κ →
    let base := 1-curveJ m δ s+kernelRatio m s/s
    0 ≤ (2-A)*base+A*curveW d m V s-B*|kernelRatio m s|+E-κ := by
  intro s q hK hN base
  have ⟨_,hY,hρ,hρs,hj⟩ := compact_kernel_inputs pos (δ := δ) ha hm hK
  have ⟨hD,hw⟩ := compact_finite_scaledW_lower (sub_pos.mpr hm) (Real.exp_pos _)
    hν hV₀ hV hcap hK
  have h := compactC_integrand_nonneg_of_numerator ha hY (sub_pos.mpr hm) hD hA hw hN
  unfold base
  rw [hρ,hρs,hj]
  simpa only [mul_div_assoc] using h

end Chord.AnalyticKernel
