module

public import Chord.ChordNegativeJGrowth
public import Chord.ChordIntegrationPolynomialGrowth

@[expose] public section

/-! The centered quadratic test function in the proof of the
negative-half curvature estimate. -/

open Set MeasureTheory

namespace Chord.AnalyticKernel

theorem negativeCenteredPolynomialParts {d : ℕ} (hd : 0 < d) {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) (c b₀ b₂ : ℝ) :
    let m := p.1
    let δ := p.2.1
    let V := p.2.2
    let T (a : ℝ) := curveWeight d m δ V (-a)
    let j (a : ℝ) := curveJ m δ (-a)
    let w (a : ℝ) := curveW d m V (-a)
    let ρ := negativeRatio m
    let F (a : ℝ) := b₀+b₂*a^2
    ∫ a in Ioi 0, T a*((a-c)*(F a*(w a-1+j a)-ρ a*(2*b₂*a))-ρ a*F a) = 0 := by
  intro m δ V T j w ρ F
  let φ (s : ℝ) := F (-s)*(-s-c)
  let φ' (s : ℝ) := -(2*b₂*(-s)*(-s-c)+F (-s))
  let A := 1+|c|
  let B := |b₀|+|b₂|
  let C := 8*(B*A+2*|b₂| *A+B)
  have hC : 0 ≤ C := by unfold C B A; positivity
  have hφ : Measurable φ := by unfold φ F; fun_prop
  have hdφ : Measurable φ' := by unfold φ' F; fun_prop
  have hDer (s : ℝ) : HasDerivAt φ (φ' s) s := by
    have hn : HasDerivAt (fun s : ℝ => -s) (-1) s := (hasDerivAt_id s).neg
    have h := (((hn.fun_pow 2).const_mul b₂).const_add b₀).mul (hn.sub_const c)
    convert h using 1
    norm_num [φ',F]
    ring
  have hParts := curve_integration_by_parts_polynomialGrowth hd hp false hC 3 hφ hdφ
    (fun a _ => hDer (-a)) ?_
  · change (∫ a in Ioi 0, curveIntegrationByPartsIntegrand d m δ V φ φ' (-1*a)) = 0 at hParts
    simp only [neg_one_mul] at hParts
    refine (setIntegral_congr_fun measurableSet_Ioi ?_).trans hParts
    intro a _
    unfold curveIntegrationByPartsIntegrand φ φ'
    simp only [neg_neg]
    change T a*((a-c)*(F a*(w a-1+j a)-ρ a*(2*b₂*a))-ρ a*F a) =
      T a*(F a*(a-c)*(w a-1+j a)-kernelRatio m (-a)*(-(2*b₂*a*(a-c)+F a)))
    rw [show kernelRatio m (-a) = -ρ a from (neg_neg _).symm]
    ring
  · intro a ha
    simp only [Bool.false_eq_true,ite_false,φ,φ',neg_neg]
    have hA : 0 ≤ A := by unfold A; positivity
    have hB : 0 ≤ B := by unfold B; positivity
    have hEnv := one_add_pow_le_growthEnvelope a ha.le 3
    have hZ : |a-c| ≤ A*(1+a) := by
      have h := abs_sub a c
      rw [abs_of_pos ha] at h
      unfold A
      nlinarith only [h,ha,mul_nonneg (abs_nonneg c) ha.le]
    have hFa : |F a| ≤ B*(1+a)^2 := by
      unfold F B
      have h := abs_add_le b₀ (b₂*a^2)
      rw [abs_mul,abs_of_nonneg (sq_nonneg a)] at h
      have h₁ := mul_nonneg (abs_nonneg b₀) (sq_nonneg a)
      have h₂ := mul_nonneg (abs_nonneg b₀) ha.le
      have h₃ := mul_nonneg (abs_nonneg b₂) ha.le
      nlinarith only [h,h₁,h₂,h₃,abs_nonneg b₂]
    have hR : |kernelRatio m (-a)| ≤ a := (kernelRatio_halfLine_bounds false hp.1 ha).1
    have hpφ : |F a*(a-c)| ≤ (B*A)*(1+a)^3 := by
      rw [abs_mul]
      exact (mul_le_mul hFa hZ (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hp' : |2*b₂*a*(a-c)+F a| ≤ (2*|b₂| *A+B)*(1+a)^2 := by
      have h := abs_add_le (2*b₂*a*(a-c)) (F a)
      simp only [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2),abs_of_pos ha] at h
      have h₁ := mul_le_mul_of_nonneg_left hZ (show 0 ≤ 2*|b₂| *a by positivity)
      have h₂ := mul_nonneg (show 0 ≤ 2*|b₂| *A by positivity) (show 0 ≤ 1+a by positivity)
      nlinarith only [h,h₁,h₂,hFa]
    have hbound : |kernelRatio m (-a)*(-(2*b₂*a*(a-c)+F a))| ≤
        (2*|b₂| *A+B)*(1+a)^3 := by
      rw [abs_mul,abs_neg]
      have h := mul_le_mul hR hp' (abs_nonneg _) ha.le
      have h' := mul_nonneg (show 0 ≤ 2*|b₂| *A+B by positivity) (sq_nonneg (1+a))
      nlinarith only [h,h']
    refine ⟨hpφ.trans ?_,hbound.trans ?_⟩
    · have h := mul_le_mul_of_nonneg_left hEnv (show 0 ≤ B*A by positivity)
      have h' := mul_nonneg (show 0 ≤ 2*|b₂| *A+B by positivity) (show 0 ≤ 1+a^3 by positivity)
      unfold C
      nlinarith only [h,h']
    · have h := mul_le_mul_of_nonneg_left hEnv (show 0 ≤ 2*|b₂| *A+B by positivity)
      have h' := mul_nonneg (show 0 ≤ B*A by positivity) (show 0 ≤ 1+a^3 by positivity)
      unfold C
      nlinarith only [h,h']

end Chord.AnalyticKernel
