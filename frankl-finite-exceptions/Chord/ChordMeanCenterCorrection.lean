module

public import Chord.ChordLevelVarianceAverage
public import Chord.ChordSignedMomentLinear

@[expose] public section

/-! The additional correction in the mean-slope pointwise tests
has zero signed average along the finite level. -/

open Set MeasureTheory Filter

namespace Chord.AnalyticKernel

theorem curveMomentIntegrable_jCentered {d : ℕ} (hd : 0 < d) {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) :
    CurveMomentIntegrable d p (fun s => curveJ p.1 p.2.1 s-1/2) := by
  intro pos σ
  let T (a : ℝ) := curveWeight d p.1 p.2.1 p.2.2 (σ*a)
  let B := 1+|p.2.1|
  have hσ : |σ| = 1 := by cases pos <;> norm_num [σ]
  have harg (a : ℝ) : σ*a = if pos then a else -a := by cases pos <;> simp [σ]
  have h₀ := integrableOn_curveWeight_power hd hp hσ 0
  have h₁ := integrableOn_curveWeight_power hd hp hσ 1
  have hI : IntegrableOn (fun a => (3/2)*T a+B*(a*T a)) (Ioi 0) := by
    simp only [pow_zero,one_mul] at h₀
    simp only [pow_one] at h₁
    exact (h₀.const_mul _).add (h₁.const_mul B)
  apply hI.mono'
  · have hT : Continuous T := (continuous_curveWeight_arg d p.1 p.2.1 hp.2.2.le).comp
      (continuous_const.mul continuous_id)
    have hρ := measurable_kernelRatio p.1
    have hj : Measurable (curveJ p.1 p.2.1) := by unfold curveJ; fun_prop
    change AEStronglyMeasurable (fun a => T a*(curveJ p.1 p.2.1 (σ*a)-1/2)) _
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with a ha
    have ht : 0 ≤ T a := (curveWeight_pos d p.1 p.2.1 (σ*a) hp.2.2.le).le
    have hJ := curveJ_abs_le_linear pos (δ := p.2.1) hp.1 (mem_Ioi.mp ha)
    rw [← harg] at hJ
    have h : |curveJ p.1 p.2.1 (σ*a)-1/2| ≤ 3/2+B*a := by
      have hz := abs_sub (curveJ p.1 p.2.1 (σ*a)) (1/2 : ℝ)
      norm_num at hz
      dsimp [B]
      linarith only [hz,hJ]
    change ‖T a*(curveJ p.1 p.2.1 (σ*a)-1/2)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left h ht).trans_eq (by ring)

theorem curveSignedIntegral_meanCenterCorrection_zero {d : ℕ} (hd : 0 < d) {m V L : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (hV : 0 < V) (hL : 0 < L) :
    let δ := chordLevelDeficit d m (V/(d : ℝ)) L
    let p : CurveParameters := (m,δ,V)
    curveSignedIntegral d p L (fun s => curveW d m V s+(curveJ m δ s-1/2)) = 0 := by
  intro δ p
  have hv : 0 < V/(d : ℝ) := div_pos hV (Nat.cast_pos.mpr hd)
  have hp : p ∈ curveParameterDomain d := ⟨hm,(chordLevelDeficit_spec hd hm hv hL).1,hV⟩
  let C : ℝ := (1+1/(d : ℝ))*V
  have hτ : CurveMomentIntegrable d p (curveTau d m V) := by
    intro pos σ
    have hσ : |σ| = 1 := by cases pos <;> norm_num [σ]
    exact integrableOn_curveWeight_tau hd hp hσ
  have hj := curveMomentIntegrable_jCentered hd hp
  have h := curveSignedIntegral_constant_variance_identity hd hm hV hL
  change curveSignedIntegral d p L (fun s => C*curveTau d m V s+(curveJ m δ s-1/2)) = 0
  rw [curveSignedIntegral_add L (hτ.smul C) hj,curveSignedIntegral_smul]
  dsimp only at h
  rw [neg_mul] at h
  change curveSignedIntegral d p L (fun s => curveJ m δ s-1/2) =
    -C*curveSignedIntegral d p L (curveTau d m V) at h
  rw [h,neg_mul,add_neg_cancel]

end Chord.AnalyticKernel
