module

public import Chord.ChordTauArgumentDerivative
public import Chord.ChordNegativeCurvatureAlgebra

@[expose] public section

/-! The first negative-half curvature integration-by-parts identity. -/

open Set MeasureTheory Filter

namespace Chord.AnalyticKernel

theorem negativeTauParts {d : ℕ} (hd : 0 < d) {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) (c : ℝ) :
    let m := p.1
    let δ := p.2.1
    let V := p.2.2
    let h : ℝ := 1/(d : ℝ)
    let T (a : ℝ) := curveWeight d m δ V (-a)
    let τ (a : ℝ) := curveTau d m V (-a)
    let j (a : ℝ) := curveJ m δ (-a)
    let ρ (a : ℝ) := -kernelRatio m (-a)
    ∫ a in Ioi 0, T a*((1+2*h)*V*(τ a)^2*(a-c)-τ a*((2-j a)*(a-c)+ρ a)) = 0 := by
  intro m δ V h T τ j ρ
  let φ (s : ℝ) := curveTau d m V s*(-s-c)
  let φ' (s : ℝ) :=
    (integrand m s/(curveDenominator d m V s)^2)*(-s-c)-curveTau d m V s
  let C := 2*((d : ℝ)/V)*(1+|c|)
  have hv : 0 < V := hp.2.2
  have hm := hp.1
  have hC : 0 ≤ C := by unfold C; positivity
  have hg : Continuous (g m) :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_g m s).continuousAt
  have hDen : Continuous (curveDenominator d m V) := by unfold curveDenominator; fun_prop
  have hτ : Continuous (curveTau d m V) :=
    hg.div hDen (fun s => (curveDenominator_pos d m s hv.le).ne')
  have hφ : Continuous φ := by unfold φ; fun_prop
  have hφ' : Measurable φ' := by unfold φ' integrand; fun_prop
  have hDer (s : ℝ) : HasDerivAt φ (φ' s) s := by
    have h := (hasDerivAt_curveTau_argument d m s hv.le).mul (((hasDerivAt_id s).neg).sub_const c)
    convert h using 1
    · rfl
    · unfold φ'
      simp only [Pi.neg_apply,id_eq,mul_neg_one,sub_eq_add_neg]
  have hParts := curve_integration_by_parts_polynomialGrowth hd hp false hC 1 hφ.measurable hφ'
    (fun a _ => hDer (-a)) ?_
  · change (∫ a in Ioi 0, curveIntegrationByPartsIntegrand d m δ V φ φ' (-1*a)) = 0 at hParts
    simp only [neg_one_mul] at hParts
    have he (a : ℝ) (ha : a ∈ Ioi 0) :
        curveIntegrationByPartsIntegrand d m δ V φ φ' (-a) =
          T a*((1+2*h)*V*(τ a)^2*(a-c)-τ a*((2-j a)*(a-c)+ρ a)) := by
      have hEq := kernelRatio_mul_tauDerivative d m (neg_ne_zero.mpr (mem_Ioi.mp ha).ne') hv.le
      unfold curveIntegrationByPartsIntegrand φ φ'
      change T a*(τ a*(-(-a)-c)*(curveW d m V (-a)-1+j a)-
        kernelRatio m (-a)*(integrand m (-a)/(curveDenominator d m V (-a))^2*(-(-a)-c)-τ a)) = _
      simp only [neg_neg,mul_sub (kernelRatio m (-a)),← mul_assoc (kernelRatio m (-a)),hEq]
      unfold ρ curveW τ h
      ring
    rwa [setIntegral_congr_fun measurableSet_Ioi he] at hParts
  · intro a ha
    simp only [Bool.false_eq_true,ite_false]
    have hτa := curveTau_range_bounds hd m (-a) hv
    have hρ : |kernelRatio m (-a)| ≤ a := (kernelRatio_halfLine_bounds false hm ha).1
    have hZ : |a-c| ≤ a+|c| := by
      simpa only [abs_of_pos ha] using abs_sub a c
    have hEq := kernelRatio_mul_tauDerivative d m (neg_ne_zero.mpr ha.ne') hv.le
    have hB : |φ (-a)| ≤ ((d : ℝ)/V)*(a+|c|) := by
      unfold φ
      rw [neg_neg,abs_mul,abs_of_nonneg hτa.1]
      exact mul_le_mul hτa.2.1 hZ (abs_nonneg _) (by positivity)
    have hF : ((d : ℝ)/V)*(a+|c|) ≤ C*(1+a^1) := by
      unfold C
      rw [pow_one]
      have hh := mul_nonneg (abs_nonneg c) ha.le
      nlinarith only [mul_le_mul_of_nonneg_left (show a+|c| ≤ 2*(1+|c|)*(1+a) by nlinarith only [hh,ha,abs_nonneg c])
        (show 0 ≤ (d : ℝ)/V by positivity)]
    refine ⟨hB.trans hF,?_⟩
    unfold φ'
    rw [neg_neg,mul_sub,← mul_assoc,hEq]
    have hsmall : |(curveTau d m V (-a)*(1-V/(d : ℝ)*curveTau d m V (-a)))*(a-c)| ≤
        ((d : ℝ)/V)*(a+|c|) := by
      rw [abs_mul,abs_mul,abs_of_nonneg hτa.1,abs_of_nonneg hτa.2.2.1]
      exact mul_le_mul ((mul_le_of_le_one_right hτa.1 hτa.2.2.2).trans hτa.2.1) hZ
        (abs_nonneg _) (by positivity)
    have hl : |kernelRatio m (-a)*curveTau d m V (-a)| ≤ a*((d : ℝ)/V) := by
      rw [abs_mul,abs_of_nonneg hτa.1]
      exact mul_le_mul hρ hτa.2.1 hτa.1 ha.le
    apply ((abs_sub _ _).trans (add_le_add hsmall hl)).trans
    unfold C
    rw [pow_one]
    have hh := mul_nonneg (abs_nonneg c) ha.le
    have hf : a+|c|+a ≤ 2*(1+|c|)*(1+a) := by nlinarith only [hh,ha,abs_nonneg c]
    exact (by linarith only [mul_le_mul_of_nonneg_left hf (show 0 ≤ (d : ℝ)/V by positivity)])

end Chord.AnalyticKernel
