module

public import Chord.ChordLevelVarianceAverage
public import Chord.ChordCurveMomentsIdentity

@[expose] public section

/-! A positive half-line integral transfers the pointwise variance
bounds to the level derivative after the affine correction integrates to zero. -/

open MeasureTheory Set

namespace Chord.AnalyticKernel

theorem integral_halfLine_bound_with_correction
    {T J C : ℝ → ℝ} {E sign : ℝ}
    (hP : IntegrableOn (fun a => a*T a) (Ioi 0))
    (hJ : IntegrableOn (fun a => T a*J a) (Ioi 0))
    (hC : IntegrableOn (fun a => T a*C a) (Ioi 0))
    (hz : (∫ a in Ioi 0, T a*C a) = 0)
    (hT : ∀ a ∈ Ioi (0 : ℝ), 0 ≤ T a)
    (hBound : ∀ a ∈ Ioi (0 : ℝ), 0 ≤ sign*(J a-a*E)+C a) :
    0 ≤ sign*((∫ a in Ioi 0, T a*J a)-E*(∫ a in Ioi 0, a*T a)) := by
  have h := setIntegral_nonneg (μ := volume) measurableSet_Ioi
    (fun a ha => mul_nonneg (hT a ha) (hBound a ha))
  have he (a : ℝ) :
      T a*(sign*(J a-a*E)+C a) =
        sign*(T a*J a)-sign*E*(a*T a)+T a*C a := by ring
  simp_rw [he] at h
  let f (x : ℝ) := sign*(T x*J x)
  let g (x : ℝ) := sign*E*(x*T x)
  let k (x : ℝ) := T x*C x
  have hf : IntegrableOn f (Ioi 0) := hJ.const_mul sign
  have hg : IntegrableOn g (Ioi 0) := hP.const_mul (sign*E)
  have hk : IntegrableOn k (Ioi 0) := hC
  change 0 ≤ ∫ x in Ioi 0, (f-g) x+k x at h
  rw [integral_add (hf.sub hg) hk] at h
  change 0 ≤ (∫ x in Ioi 0, f x-g x)+(∫ x in Ioi 0, k x) at h
  rw [integral_sub hf hg] at h
  unfold f g k at h
  rw [hz,add_zero,integral_const_mul,integral_const_mul] at h
  linarith only [h]

theorem finiteChordLevel_varianceBound_of_halfLine {d : ℕ} (hd : 0 < d) {m V L : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (hV : 0 < V) (hL : 0 < L) {E sign : ℝ}
    (hBound : let δ := chordLevelDeficit d m (V/(d : ℝ)) L
      ∀ pos : Bool,
        let σ : ℝ := if pos then 1 else -1
        0 ≤ sign*((∫ a in Ioi 0, curveWeight d m δ V (σ*a)*
          (σ*(curveJ m δ (σ*a)-1/2)))-E*(∫ a in Ioi 0, a*curveWeight d m δ V (σ*a)))) :
    0 ≤ sign*(V*levelDifferential d L m V (0,1)-E) := by
  let δ := chordLevelDeficit d m (V/(d : ℝ)) L
  let T := curveWeight d m δ V
  let j (s : ℝ) := curveJ m δ s-1/2
  let p : CurveParameters := (m,δ,V)
  have hv : 0 < V/(d : ℝ) := div_pos hV (Nat.cast_pos.mpr hd)
  have hp : p ∈ curveParameterDomain d := ⟨hm,(chordLevelDeficit_spec hd hm hv hL).1,hV⟩
  have hS := curveSignedIntegral_identity_pos hd hp hL.le
  have h := curveSignedIntegral_constant_variance_identity hd hm hV hL
  have hSlope := finiteChordLevel_varianceDerivative_eq hd hm hV hL
  have he : V*levelDifferential d L m V (0,1) =
      curveSignedIntegral d p L j / curveSignedIntegral d p L id := by
    change curveSignedIntegral d p L j =
      -(1+1/(d : ℝ))*V*curveSignedIntegral d p L (curveTau d m V) at h
    rw [hSlope,h]
    ring
  rw [he,div_sub' hS.ne',← mul_div_assoc]
  apply div_nonneg _ hS.le
  clear h hSlope he
  have hplus := hBound true
  have hminus := hBound false
  simp only [ite_true,one_mul] at hplus
  simp only [Bool.false_eq_true,ite_false,neg_one_mul,mul_neg,integral_neg] at hminus
  have hminus' := mul_nonneg hL.le hminus
  unfold curveSignedIntegral
  simp only [p,j,δ,id_eq,mul_comm (curveWeight d _ _ _ _),neg_mul,integral_neg]
  simp only [mul_comm (curveWeight d _ _ _ _)] at hplus hminus'
  nlinarith only [hplus,hminus']

end Chord.AnalyticKernel
