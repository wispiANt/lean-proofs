module

public import Chord.ChordLevelMeanAverage
public import Chord.ChordMeanCenterCorrection
public import Chord.ChordSignedHalfLineBound

@[expose] public section

/-! The mean-slope inequalities follow from positive half-line
bounds with the centered correction used in the certificates. -/

open Set MeasureTheory Filter

namespace Chord.AnalyticKernel

theorem curveMomentIntegrable_jMean {d : ℕ} (hd : 0 < d) {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) :
    CurveMomentIntegrable d p (fun s => curveJ p.1 p.2.1 s*kernelMomentMean p.1 s) := by
  intro pos σ
  let T (a : ℝ) := curveWeight d p.1 p.2.1 p.2.2 (σ*a)
  let B := 1+|p.2.1|
  have hσ : |σ| = 1 := by cases pos <;> norm_num [σ]
  have harg (a : ℝ) : σ*a = if pos then a else -a := by cases pos <;> simp [σ]
  have h₁ := integrableOn_curveWeight_power hd hp hσ 1
  have h₂ := integrableOn_curveWeight_power hd hp hσ 2
  have hI : IntegrableOn (fun a => a*T a+B*(a^2*T a)) (Ioi 0) := by
    simp only [pow_one] at h₁
    exact h₁.add (h₂.const_mul B)
  apply hI.mono'
  · have hT : Continuous T := (continuous_curveWeight_arg d p.1 p.2.1 hp.2.2.le).comp
      (continuous_const.mul continuous_id)
    have hρ := measurable_kernelRatio p.1
    have hφ := continuous_kernelMomentMean p.1
    have hj : Measurable (curveJ p.1 p.2.1) := by unfold curveJ; fun_prop
    change AEStronglyMeasurable (fun a => T a*(curveJ p.1 p.2.1 (σ*a)*kernelMomentMean p.1 (σ*a))) _
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with a ha
    have ha' := mem_Ioi.mp ha
    have ht : 0 ≤ T a := (curveWeight_pos d p.1 p.2.1 (σ*a) hp.2.2.le).le
    have hJ := curveJ_abs_le_linear pos (δ := p.2.1) hp.1 ha'
    rw [← harg] at hJ
    have hφ := kernelMomentMean_abs_le p.1 (σ*a)
    rw [abs_mul,hσ,one_mul,abs_of_pos ha'] at hφ
    change ‖T a*(curveJ p.1 p.2.1 (σ*a)*kernelMomentMean p.1 (σ*a))‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ht,abs_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hJ hφ (abs_nonneg _) (by positivity)) ht).trans_eq (by ring)

theorem finiteChordLevel_meanSlope_bound_from_halfLines {d : ℕ} (hd : 0 < d)
    {m V L M sign β : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (hV : 0 < V) (hL : 0 < L)
    (hc : let δ := chordLevelDeficit d m (V/(d : ℝ)) L
      let F (s : ℝ) := curveJ m δ s*kernelMomentMean m s
      let G (s : ℝ) := curveW d m V s+(curveJ m δ s-1/2)
      ∀ pos : Bool,
        let σ : ℝ := if pos then 1 else -1
        0 ≤ sign*((∫ a in Ioi 0, curveWeight d m δ V (σ*a)*(σ*(F (σ*a)+β*G (σ*a))))-
          M*(∫ a in Ioi 0, a*curveWeight d m δ V (σ*a)))) :
    0 ≤ sign*(-levelDifferential d L m V (1,0)-M) := by
  let δ := chordLevelDeficit d m (V/(d : ℝ)) L
  let p : CurveParameters := (m,δ,V)
  let D := levelDifferential d L m V (1,0)
  let F (s : ℝ) := curveJ m δ s*kernelMomentMean m s
  let G (s : ℝ) := curveW d m V s+(curveJ m δ s-1/2)
  have hv : 0 < V/(d : ℝ) := div_pos hV (Nat.cast_pos.mpr hd)
  have hp : p ∈ curveParameterDomain d := ⟨hm,(chordLevelDeficit_spec hd hm hv hL).1,hV⟩
  have hτ : CurveMomentIntegrable d p (curveTau d m V) := by
    intro pos σ
    have hσ : |σ| = 1 := by cases pos <;> norm_num [σ]
    exact integrableOn_curveWeight_tau hd hp hσ
  have hG : CurveMomentIntegrable d p G :=
    (hτ.smul ((1+1/(d : ℝ))*V)).add (curveMomentIntegrable_jCentered hd hp)
  have hF : CurveMomentIntegrable d p F := curveMomentIntegrable_jMean hd hp
  have hi : curveSignedIntegral d p L G = 0 := curveSignedIntegral_meanCenterCorrection_zero hd hm hV hL
  have hs := signedMoment_scaled_bound_of_halfLines hL.le hF hG hi hc
  have hA := curveSignedIntegral_identity_pos hd hp hL.le
  have he : (-D)*curveSignedIntegral d p L id = curveSignedIntegral d p L F :=
    curveSignedIntegral_meanIdentity hd hm hV hL
  rw [← he] at hs
  apply nonneg_of_mul_nonneg_left _ hA
  change 0 ≤ sign*(-D-M)*curveSignedIntegral d p L id
  convert hs using 1
  ring

end Chord.AnalyticKernel
