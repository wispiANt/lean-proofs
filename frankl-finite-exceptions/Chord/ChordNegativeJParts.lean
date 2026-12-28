module

public import Chord.ChordNegativeJGrowth
public import Chord.ChordNegativeCurvatureAlgebra
public import Chord.ChordIntegrationPolynomialGrowth

@[expose] public section

/-! The integration-by-parts identity for
((κ+j)(a-c)-ρ) on the negative half-line. -/

open Set MeasureTheory

namespace Chord.AnalyticKernel

theorem negativeJParts {d : ℕ} (hd : 0 < d) {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) (κ c : ℝ) :
    let m := p.1
    let δ := p.2.1
    let V := p.2.2
    let T (a : ℝ) := curveWeight d m δ V (-a)
    let j (a : ℝ) := curveJ m δ (-a)
    let ρ := negativeRatio m
    let ρ' (a : ℝ) := 1+(1-m)*ρ a-negativeKernelQuotient m a
    let j' := negativeJDerivative m δ
    let w (a : ℝ) := curveW d m V (-a)
    ∫ a in Ioi 0, T a*(w a*((κ+j a)*(a-c)-ρ a)-
      ((a-c)*((κ+j a)*(1-j a)+ρ a*j' a)+ρ a*(κ+2*j a-1-ρ' a))) = 0 := by
  intro m δ V T j ρ ρ' j' w
  let φ (s : ℝ) := (κ+curveJ m δ s)*(-s-c)+kernelRatio m s
  let φ' (s : ℝ) := -j' (-s)*(-s-c)-(κ+curveJ m δ s)+ρ' (-s)
  let H := 1+|δ|
  let A := |κ|+1+H
  let B := 1+|c|
  let G := 5+6*|δ|
  let C := 8*(G*B+A+5+A*B)
  have hC : 0 ≤ C := by unfold C G B A H; positivity
  have hρM := measurable_kernelRatio m
  have hjM : Measurable (curveJ m δ) := by unfold curveJ; fun_prop
  have hR : Measurable ρ := by unfold ρ negativeRatio; fun_prop
  have hQ : Measurable (negativeKernelQuotient m) := by unfold negativeKernelQuotient negativeRatio; fun_prop
  have hD : Measurable j' := by unfold j' negativeJDerivative negativeRatio; fun_prop
  have hφ : Measurable φ := by unfold φ; fun_prop
  have hφ' : Measurable φ' := by unfold φ' ρ'; fun_prop
  have hDer (a : ℝ) (ha : 0 < a) : HasDerivAt φ (φ' (-a)) (-a) := by
    have hn : HasDerivAt (fun s : ℝ => -s) (-1) (-a) := (hasDerivAt_id (-a)).neg
    have hj₀ : HasDerivAt (fun a => curveJ m δ (-a)) (j' a) (-(-a)) := by
      simpa only [neg_neg] using hasDerivAt_curveJ_negative (m := m) (δ := δ) ha
    have hρ₀ : HasDerivAt ρ (ρ' a) (-(-a)) := by
      simpa only [neg_neg] using hasDerivAt_negativeRatio m ha
    have hJ := hj₀.comp (-a) hn
    have hR' := (hρ₀.comp (-a) hn).neg
    have h := ((hJ.const_add κ).mul (hn.sub_const c)).add hR'
    convert h using 1
    · unfold φ Function.comp ρ negativeRatio
      funext s
      simp only [Pi.add_apply,Pi.neg_apply,Pi.mul_apply,neg_neg]
    · unfold φ' ρ' ρ j'
      simp only [Function.comp_apply,neg_neg]
      ring
  have hParts := curve_integration_by_parts_polynomialGrowth hd hp false hC 3 hφ hφ'
    (fun a ha => hDer a ha) ?_
  · change (∫ a in Ioi 0, curveIntegrationByPartsIntegrand d m δ V φ φ' (-1*a)) = 0 at hParts
    simp only [neg_one_mul] at hParts
    have he (a : ℝ) (_ha : a ∈ Ioi 0) :
        curveIntegrationByPartsIntegrand d m δ V φ φ' (-a) =
          T a*(w a*((κ+j a)*(a-c)-ρ a)-
            ((a-c)*((κ+j a)*(1-j a)+ρ a*j' a)+ρ a*(κ+2*j a-1-ρ' a))) := by
      unfold curveIntegrationByPartsIntegrand φ φ'
      simp only [neg_neg]
      rw [show kernelRatio m (-a) = -ρ a from (neg_neg _).symm]
      change T a*(((κ+j a)*(a-c)+ -ρ a)*(w a-1+j a)-
        (-ρ a)*(-j' a*(a-c)-(κ+j a)+ρ' a)) = _
      ring
    rwa [setIntegral_congr_fun measurableSet_Ioi he] at hParts
  · intro a ha
    simp only [Bool.false_eq_true,ite_false]
    have hz : |a-c| ≤ B*(1+a) := by
      have h := abs_sub a c
      rw [abs_of_pos ha] at h
      unfold B
      nlinarith only [h,ha,abs_nonneg c,mul_nonneg (abs_nonneg c) ha.le]
    obtain ⟨hR₀,hR₁⟩ := negativeRatio_range hp.1 ha
    have hRabs : |kernelRatio m (-a)| = ρ a := abs_of_neg (neg_pos.mp hR₀)
    have hjA : |κ+j a| ≤ A*(1+a) := by
      have hJ := curveJ_abs_le_linear false (δ := δ) hp.1 ha
      have hh := (abs_add_le κ (j a)).trans (add_le_add_right hJ |κ|)
      unfold A H
      change |κ+j a| ≤ _ at hh
      nlinarith only [hh,ha,abs_nonneg κ,abs_nonneg δ,
        mul_nonneg (abs_nonneg κ) ha.le,mul_nonneg (abs_nonneg δ) ha.le]
    have hR' := negativeRatio_derivative_bound hp.1 ha
    have hRD := negativeRatio_mul_negativeJDerivative_bound (δ := δ) hp.1 ha
    have hA₀ : 0 ≤ A := by unfold A H; positivity
    have hB₀ : 0 ≤ B := by unfold B; positivity
    have hG₀ : 0 ≤ G := by unfold G; positivity
    have hP : |φ (-a)| ≤ (A*B+1)*(1+a)^3 := by
      unfold φ
      simp only [neg_neg]
      change |(κ+j a)*(a-c)+kernelRatio m (-a)| ≤ _
      apply (abs_add_le _ _).trans
      rw [abs_mul,hRabs]
      have hh := mul_le_mul hjA hz (abs_nonneg _) (by positivity)
      have hpow : 1+a ≤ (1+a)^2 := by nlinarith only [ha,sq_nonneg a]
      have hpow' : (1+a)^2 ≤ (1+a)^3 := by
        rw [pow_succ]
        exact le_mul_of_one_le_right (sq_nonneg _) (show (1 : ℝ) ≤ 1+a from le_add_of_nonneg_right ha.le)
      calc
        _ ≤ (A*(1+a))*(B*(1+a))+a := add_le_add hh hR₁
        _ ≤ (A*B+1)*(1+a)^2 := by nlinarith only [hpow]
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow' (by positivity)
    have hP' : |kernelRatio m (-a)*φ' (-a)| ≤ (G*B+A+2)*(1+a)^3 := by
      unfold φ'
      simp only [neg_neg]
      have he : kernelRatio m (-a)*(-j' a*(a-c)-(κ+j a)+ρ' a) =
          (ρ a*j' a)*(a-c)+ρ a*(κ+j a)-ρ a*ρ' a := by
        change kernelRatio m (-a)*_ = _
        unfold ρ negativeRatio
        ring
      rw [he]
      apply (abs_sub _ _).trans
      apply (add_le_add_left (abs_add_le _ _) _).trans
      rw [abs_mul (ρ a*j' a) (a-c),abs_mul (ρ a) (κ+j a),abs_mul (ρ a) (ρ' a),abs_of_pos hR₀]
      have h₂ := mul_le_mul hRD hz (abs_nonneg _) (by positivity : 0 ≤ G*(1+a)^2)
      have h₃ := mul_le_mul hR₁ hjA (abs_nonneg _) ha.le
      have h₄ := mul_le_mul hR₁ hR' (abs_nonneg _) ha.le
      have hpow : a*(1+a) ≤ (1+a)^3 := by nlinarith only [ha,pow_nonneg ha.le 3,sq_nonneg a]
      have h₅ := mul_le_mul_of_nonneg_left hpow (show 0 ≤ A+2 by positivity)
      nlinarith only [h₂,h₃,h₄,h₅]
    have hEnv := one_add_pow_le_growthEnvelope a ha.le 3
    refine ⟨hP.trans ?_,hP'.trans ?_⟩
    · have h₁ := mul_le_mul_of_nonneg_left hEnv (show 0 ≤ A*B+1 by positivity)
      have h₂ := mul_nonneg (show 0 ≤ (G*B+A+4)*8 by positivity) (show 0 ≤ 1+a^3 by positivity)
      unfold C
      linarith only [h₁,h₂]
    · have h₁ := mul_le_mul_of_nonneg_left hEnv (show 0 ≤ G*B+A+2 by positivity)
      have h₂ := mul_nonneg (show 0 ≤ (3+A*B)*8 by positivity) (show 0 ≤ 1+a^3 by positivity)
      unfold C
      linarith only [h₁,h₂]

end Chord.AnalyticKernel
