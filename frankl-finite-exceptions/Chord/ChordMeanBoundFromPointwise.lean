module

public import Chord.ChordMeanSlopeFromMoments
public import Chord.ChordVarianceBoundFromPointwise

@[expose] public section

/-! The pointwise mean bound includes two corrections. The affine
correction integrates to zero on each half-line. The centered
correction integrates to zero in the signed mean. -/

open Set MeasureTheory Filter

namespace Chord.AnalyticKernel

theorem finiteChordLevel_meanSlope_bound_of_pointwise {d : ℕ} (hd : 0 < d)
    {m V L M sign β : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (hV : 0 < V) (hL : 0 < L)
    (A B : Bool → ℝ)
    (hPoint : let δ := chordLevelDeficit d m (V/(d : ℝ)) L
      let p : CurveParameters := (m,δ,V)
      ∀ (pos : Bool) (a : ℝ), 0 < a →
        let s := if pos then a else -a
        let F := curveJ m δ s*kernelMomentMean m s
        let G := curveW d m V s+(curveJ m δ s-1/2)
        0 ≤ sign*((F+β*G)/s-M)+curveAffineCorrection d p (A pos) (B pos) s) :
    0 ≤ sign*(-levelDifferential d L m V (1,0)-M) := by
  apply finiteChordLevel_meanSlope_bound_from_halfLines hd hm hV hL (β := β)
  intro δ F G pos σ
  let p : CurveParameters := (m,δ,V)
  let T (a : ℝ) := curveWeight d m δ V (σ*a)
  let J (a : ℝ) := σ*(F (σ*a)+β*G (σ*a))
  let C (a : ℝ) := a*curveAffineCorrection d p (A pos) (B pos) (σ*a)
  have hσ : |σ| = 1 := by cases pos <;> norm_num [σ]
  have harg (a : ℝ) : σ*a = if pos then a else -a := by cases pos <;> simp [σ]
  have hσSq : σ*σ = 1 := by cases pos <;> norm_num [σ]
  have hv : 0 < V/(d : ℝ) := div_pos hV (Nat.cast_pos.mpr hd)
  have hp : p ∈ curveParameterDomain d := ⟨hm,(chordLevelDeficit_spec hd hm hv hL).1,hV⟩
  have hI₁ : IntegrableOn (fun a => a*T a) (Ioi 0) := by
    simpa only [pow_one] using integrableOn_curveWeight_power hd hp hσ 1
  have hτ : CurveMomentIntegrable d p (curveTau d m V) := by
    intro side α
    have hα : |α| = 1 := by cases side <;> norm_num [α]
    exact integrableOn_curveWeight_tau hd hp hα
  have hG : CurveMomentIntegrable d p G :=
    (hτ.smul ((1+1/(d : ℝ))*V)).add (curveMomentIntegrable_jCentered hd hp)
  have hF : CurveMomentIntegrable d p F := curveMomentIntegrable_jMean hd hp
  have hJ : IntegrableOn (fun a => T a*J a) (Ioi 0) := by
    have h := (((hF.add (hG.smul β)).smul σ) pos)
    exact h
  have hCorr (a : ℝ) : T a*C a = a*T a*curveAffineCorrection d p (A pos) (B pos) (σ*a) := by
    unfold C
    ring
  have hC : IntegrableOn (fun a => T a*C a) (Ioi 0) := by
    simp_rw [hCorr]
    exact curveWeightedAffineCorrection_integrable hd hp pos (A pos) (B pos)
  have hC₀ : ∫ a in Ioi 0, T a*C a = 0 := by
    simp_rw [hCorr]
    exact curveAffineCorrection_integral_eq_zero hd hp pos (A pos) (B pos)
  apply integral_halfLine_bound_with_correction hI₁ hJ hC hC₀
    (fun a _ => (curveWeight_pos d m δ (σ*a) hV.le).le)
  intro a ha
  have ha' := mem_Ioi.mp ha
  have h := hPoint pos a ha'
  rw [← harg a] at h
  have he : a*((F (σ*a)+β*G (σ*a))/(σ*a)) = J a := by
    have hσ₀ : σ ≠ 0 := by intro hn; simp [hn] at hσSq
    unfold J
    calc
      _ = (F (σ*a)+β*G (σ*a))/σ := by field_simp [hσ₀,ha'.ne']
      _ = _ := (div_eq_iff hσ₀).mpr (by
        rw [mul_right_comm,hσSq,one_mul])
  have hMul := mul_nonneg ha'.le h
  change 0 ≤ a*(sign*((F (σ*a)+β*G (σ*a))/(σ*a)-M)+curveAffineCorrection d p (A pos) (B pos) (σ*a))
    at hMul
  have he' : a*(sign*((F (σ*a)+β*G (σ*a))/(σ*a)-M)+curveAffineCorrection d p (A pos) (B pos) (σ*a)) =
      sign*(J a-a*M)+C a := by
    rw [mul_add,← mul_assoc,mul_comm a sign,mul_assoc,mul_sub,he]
  rwa [he'] at hMul

end Chord.AnalyticKernel
