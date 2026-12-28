module

public import Chord.ECBoxRange
public import Chord.ChordLemma10Curvature
public import Chord.ChordNegativeECTail
public import Chord.ChordPositiveCTail

@[expose] public section

/-! E and C on the whole range, for every a > 0. -/

open Set

namespace Chord.AnalyticKernel.MeanBox

theorem curve_eq (pos : Bool) {d : ℕ} {a m δ V : ℝ} (ha : 0 < a) :
    let s := if pos then a else -a
    let u := tilt pos m*a
    curveJ m δ s = (if pos then δ else 1-δ)*(a*ratio a u)+excess a u ∧
    curveW d m V s = (1+1/(d : ℝ))*V*(grow a u/(1+V/(d : ℝ)*grow a u)) ∧
    kernelRatio m s/s = ratio a u ∧ |kernelRatio m s| = a*ratio a u ∧ |s| = a := by
  intro s u
  have hr := ratio_pos ha u
  have hY := Y_pos ha
  have hk : kernelRatio m s = (if pos then 1 else -1)*(a*ratio a u) := kernelRatio_eq pos m ha
  have hg : g m s = grow a u := g_eq pos m a
  clear_value u
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold curveJ
    rw [hk,excess,damp]; unfold s
    have hE := Real.exp_pos (-a)
    cases pos
    · simp only [Bool.false_eq_true,ite_false]
      rw [show Real.exp (-a)-1 = -Y a by unfold Y; ring,show Real.exp (-a) = 1-Y a by unfold Y; ring]
      field_simp; ring
    · simp only [ite_true]
      have h₁ : 1/(Real.exp a-1) = Real.exp (-a)/Y a := by
        have h₂ : Real.exp a*Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
        have h₃ : Real.exp a-1 = Real.exp a*Y a := by unfold Y; linear_combination h₂
        rw [h₃,div_eq_div_iff (mul_pos (Real.exp_pos _) hY).ne' hY.ne']
        linear_combination (-Y a)*h₂
      rw [h₁]; ring
  · unfold curveW curveTau curveDenominator; rw [hg]
  · rw [hk]; unfold s; cases pos <;> simp <;> field_simp
  · rw [hk]; cases pos <;> simp [abs_of_pos ha,abs_of_pos hr]
  · cases pos <;> simp [s,abs_of_pos ha]

variable {d : ℕ} {m δ V a : ℝ}

theorem ec_box (ha : 0 < a) (ha₁ : a ≤ 16) (hm : m ∈ Ioc 0 (1/2)) (hδ : δ ∈ Icc ((2-m)/3) (28/25))
    (hV₀ : 0 ≤ V) (hV : lowerEOriginVariance m δ ≤ V) (hcap : V/(d : ℝ) ≤ chordRangeVarianceCap m) (w : Bound) (pos : Bool) :
    0 ≤ ecValue w pos m δ ((1+1/(d : ℝ))*V) (V/(d : ℝ)) a := by
  have hp : 0 ≤ V/(d : ℝ) := by positivity
  refine ecValue_nonneg ha hm hp (fun w pos last => edge_nonneg ha ha₁ hm hp hcap w pos last) hδ (hV.trans ?_) w pos
  have : 0 ≤ 1/(d : ℝ)*V := by positivity
  linarith

theorem pointwiseE_box (ha : 0 < a) (ha₁ : a ≤ 16) (hm : m ∈ Ioc 0 (1/2)) (hδ : δ ∈ Icc ((2-m)/3) (28/25))
    (hV₀ : 0 ≤ V) (hV : lowerEOriginVariance m δ ≤ V) (hcap : V/(d : ℝ) ≤ chordRangeVarianceCap m) (lower pos : Bool) :
    chordPointwiseE d m δ V lower pos a := by
  have h := ec_box ha ha₁ hm hδ hV₀ hV hcap (if lower then .lower else .upper) pos
  obtain ⟨e₁,e₂,e₃,e₄,e₅⟩ := curve_eq pos (d := d) (m := m) (δ := δ) (V := V) ha
  unfold chordPointwiseE curveAffineCorrection
  dsimp only at e₁ e₂ e₃ e₄ e₅ ⊢
  rw [e₁,e₂,e₃,e₄,e₅]
  unfold ecValue Zec at h
  generalize grow a (tilt pos m*a)/(1+V/(d : ℝ)*grow a (tilt pos m*a)) = s at *
  generalize ratio a (tilt pos m*a) = ra at *
  generalize excess a (tilt pos m*a) = k at *
  cases lower <;> cases pos <;>
    simp only [Bound.γ,Bound.τ,Bound.const,Bound.rate,Bound.A₀,Bound.A₁,Bool.false_eq_true,ite_true,ite_false] at h ⊢ <;>
    refine h.trans_eq ?_ <;> field_simp <;> ring

theorem pointwiseC_box (ha : 0 < a) (ha₁ : a ≤ 16) (hm : m ∈ Ioc 0 (1/2)) (hδ : δ ∈ Icc ((2-m)/3) (28/25))
    (hV₀ : 0 ≤ V) (hV : lowerEOriginVariance m δ ≤ V) (hcap : V/(d : ℝ) ≤ chordRangeVarianceCap m) (pos : Bool) :
    chordPointwiseC d m δ V pos a := by
  have h := ec_box ha ha₁ hm hδ hV₀ hV hcap .curv pos
  obtain ⟨e₁,e₂,e₃,e₄,e₅⟩ := curve_eq pos (d := d) (m := m) (δ := δ) (V := V) ha
  unfold chordPointwiseC curveAffineCorrection
  dsimp only at e₁ e₂ e₃ e₄ e₅ ⊢
  rw [e₁,e₂,e₃,e₄,e₅]
  unfold ecValue Zec at h
  cases pos <;>
    simp only [Bound.γ,Bound.τ,Bound.const,Bound.rate,Bound.A₀,Bound.A₁,NegativeCurvatureData.finite,
      Bool.false_eq_true,ite_true,ite_false] at h ⊢ <;>
    refine h.trans_eq ?_ <;> ring

theorem cap_quarter (m : ℝ) : chordRangeVarianceCap m ≤ 1/4 := by
  unfold chordRangeVarianceCap
  split
  · nlinarith only [sq_nonneg (m+chordRangeWidth m-1/2)]
  · exact le_rfl

theorem pointwiseE_tail (ha : 16 ≤ a) (hm : m ∈ Ioc 0 (1/2)) (hδ : δ ∈ Icc ((2-m)/3) (28/25))
    (hV : lowerEOriginVariance m δ ≤ V) (hcap : V/(d : ℝ) ≤ chordRangeVarianceCap m) (lower pos : Bool) :
    chordPointwiseE d m δ V lower pos a := by
  have ha₀ : 0 < a := by linarith
  have ha₂ : 12 ≤ a := by linarith
  have hcap' := hcap.trans (cap_quarter m)
  cases pos
  · cases lower
    · have h := negativeEC_tail_pointwise .upperE ha hm hδ hV hcap
      norm_num [chordPointwiseE,curveAffineCorrection,NegativeECTest.negativeTailBound,
        NegativeECTest.weights,originUpperEA₀,originUpperEA₁,abs_of_pos ha₀] at h ⊢
      nlinarith only [h]
    · have h := negativeEC_tail_pointwise .lowerE ha hm hδ hV hcap
      norm_num [chordPointwiseE,curveAffineCorrection,NegativeECTest.negativeTailBound,
        NegativeECTest.weights,lowerEOriginA₀,lowerEOriginA₁,abs_of_pos ha₀] at h ⊢
      nlinarith only [h]
  · cases lower
    · have h := positiveUpperE_tail_pointwise ha₂ hm hδ hV hcap'
      simp only [chordPointwiseE,curveAffineCorrection,abs_of_pos ha₀,ite_true,Bool.false_eq_true,ite_false] at h ⊢
      linarith only [h]
    · have h := positiveLowerE_tail_pointwise ha₂ hm hδ hV hcap'
      simp only [chordPointwiseE,curveAffineCorrection,abs_of_pos ha₀,ite_true] at h ⊢
      linarith only [h]

theorem pointwiseC_tail (ha : 16 ≤ a) (hm : m ∈ Ioc 0 (1/2)) (hδ : δ ∈ Icc ((2-m)/3) (28/25))
    (hV : lowerEOriginVariance m δ ≤ V) (hcap : V/(d : ℝ) ≤ chordRangeVarianceCap m) (pos : Bool) :
    chordPointwiseC d m δ V pos a := by
  have ha₀ : 0 < a := by linarith
  cases pos
  · have h := negativeEC_tail_pointwise .curvature ha hm hδ hV hcap
    norm_num [chordPointwiseC,curveAffineCorrection,NegativeCurvatureData.finite,
      NegativeECTest.negativeTailBound,NegativeECTest.weights,originCA₀,originCA₁,abs_of_pos ha₀] at h ⊢
    nlinarith only [h]
  · have h := positiveC_tail_pointwise (le_trans (by norm_num) ha) hm hδ hV (hcap.trans (cap_quarter m))
    simp only [chordPointwiseC,curveAffineCorrection,NegativeCurvatureData.finite,abs_of_pos ha₀,ite_true] at h ⊢
    linarith only [h]

/-- E and C with no compact table. -/
theorem pointwiseEC (hm : m ∈ Ioc 0 (1/2)) (hδ : δ ∈ Icc ((2-m)/3) (28/25)) (hV₀ : 0 ≤ V)
    (hV : lowerEOriginVariance m δ ≤ V) (hcap : V/(d : ℝ) ≤ chordRangeVarianceCap m) :
    (∀ (lower pos : Bool) (a : ℝ), 0 < a → chordPointwiseE d m δ V lower pos a) ∧
    ∀ (pos : Bool) (a : ℝ), 0 < a → chordPointwiseC d m δ V pos a :=
  ⟨fun lower pos a ha => (le_total a 16).elim (fun h => pointwiseE_box ha h hm hδ hV₀ hV hcap lower pos)
      (fun h => pointwiseE_tail h hm hδ hV hcap lower pos),
    fun pos a ha => (le_total a 16).elim (fun h => pointwiseC_box ha h hm hδ hV₀ hV hcap pos)
      (fun h => pointwiseC_tail h hm hδ hV hcap pos)⟩

end Chord.AnalyticKernel.MeanBox
