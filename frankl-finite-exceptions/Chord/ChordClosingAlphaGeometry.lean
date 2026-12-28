module

public import Chord.ChordClosingAlphaOne
public import Chord.ChordClosingAlphaTwo
public import Chord.ChordClosingGammaApplications

@[expose] public section

/-! Apply the two smaller-deficit scalar certificates to the
quantile geometry and the exact interpolation coefficient. -/

open Set

namespace Chord.AnalyticKernel

theorem chord_closing_alpha_from_geometry (rankOne : Bool) {s ω c δ₀ δ₁ f m₁ m₂ γ X : ℝ}
    (hs : 0 < s) (hω : 0 < ω) (hc : c ∈ Icc (1 : ℝ) (11/10))
    (hδ : δ₀ ∈ Icc (2/3 : ℝ) 1) (hδ₁ : δ₀ ≤ δ₁)
    (hf : f ∈ Ioo 0 1) (hm₁ : 0 ≤ m₁) (hγcap : γ ≤ 1/(1-f)) :
    let h := s*ω
    let b := c*h
    let w := s+b
    let D := 1-2*s-b
    let Vi := (1-s)/ω
    let Q := (δ₀-s)*c/(2*Vi)
    let q := if rankOne then f*Q else 0
    let e := f*(1-b)-2*s-(1-f)*q
    let t := c*e/Vi
    let E := -(38/100)+472/1000*δ₀+155/1000*s-317/1000*b
    w ≤ 1/2 → h ≤ 1/7 → 0 ≤ e →
    (rankOne = true → ω = 1/(1+δ₀)) →
    (rankOne = false → ω ≤ 1/(2+δ₀) ∧ s < 1/3) →
    γ = ((1-b+q)/D-t)/(1+f*t) →
    X = (c-1)/b+(1-f)*m₂+f*m₁ →
    458/1000-(23/100)*δ₀-(8/100)*w ≤ m₁ →
    m₂ ≤ 39/100-(2/100)*min δ₁ 1+(11/100)*w →
    (0 < E → E*D/(w*(1-w)) ≤ X) →
    m₂-m₁ ≤ γ*X := by
  intro h b w D Vi Q q e t E hw hh he hRankOne hRankTwo hγ hX hM hU hE
  have hc₀ := zero_lt_one.trans_le hc.1
  have hb : 0 < b := mul_pos hc₀ (mul_pos hs hω)
  have hs₁ : s < 1/2 := by unfold w at hw; linarith only [hw,hb]
  have hsComplement : 0 < 1-s := by linarith only [hs₁]
  have hVi : 0 < Vi := div_pos hsComplement hω
  have hQ : 0 ≤ Q := div_nonneg (mul_nonneg (by linarith only [hδ.1,hs₁]) hc₀.le) (by positivity)
  have hq : 0 ≤ q := by
    unfold q
    split
    · exact mul_nonneg hf.1.le hQ
    · exact le_rfl
  have hD : 0 < D := by unfold D; unfold w at hw; linarith only [hw,hb]
  have hD₁ : D ≤ 1 := by unfold D; linarith only [hs,hb]
  have heD : e ≤ D := by
    have hh := mul_nonneg (sub_nonneg.mpr hf.2.le) (show 0 ≤ 1-b+q by unfold w at hw; linarith only [hw,hs,hq])
    unfold e D
    nlinarith only [hh]
  have hU' : m₂ ≤ 39/100-(2/100)*δ₀+(11/100)*w := by
    have hδ' := le_min hδ₁ hδ.2
    linarith only [hU,hδ']
  cases rankOne
  · obtain ⟨hω',hs'⟩ := hRankTwo rfl
    have hT : t = c*e*ω/(1-s) := by unfold t Vi; field_simp [hω.ne',hsComplement.ne'] <;> ring
    have H := Closing.alpha_two_comparison (m₂ := m₂) (X := X) hδ ⟨hs,hs'⟩ hc ⟨hω,hω'⟩ hf hm₁ hγcap
    apply H _ _ _ _ _ _ _
    · simpa only [e,q,Bool.false_eq_true,ite_false,mul_zero,sub_zero,b,h,mul_assoc] using he
    · simpa only [e,q,Bool.false_eq_true,ite_false,mul_zero,sub_zero,b,h,D,mul_assoc] using heD
    · simpa only [hT,e,q,Bool.false_eq_true,ite_false,mul_zero,sub_zero,add_zero,b,h,D,mul_assoc] using hγ
    · simpa only [b,h,mul_assoc] using hX
    · simpa only [w,b,h,mul_assoc] using hM
    · simpa only [w,b,h,mul_assoc] using hU'
    · simpa only [E,w,b,h,D,mul_assoc] using hE
  · have hω' := hRankOne rfl
    have hVi' : Vi = (1+δ₀)*(1-s) := by
      unfold Vi
      rw [hω']
      field_simp [show 1+δ₀ ≠ 0 by linarith only [hδ.1]] <;> ring
    have hs' : s ≤ (1+δ₀)/7 := by
      have hh' : s/(1+δ₀) ≤ (1/7 : ℝ) := by
        simpa only [h,hω',mul_one_div] using hh
      have h := (div_le_iff₀ (show 0 < 1+δ₀ by linarith only [hδ.1])).mp hh'
      exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 7)).mpr (by linarith only [h])
    have hq' : q = f*Q := rfl
    have hGamma : ((1-b)/D+f*Q-t)/(1+f*t) ≤ γ := by
      have ht : 0 ≤ t := div_nonneg (mul_nonneg hc₀.le he) hVi.le
      rw [hγ,hq',add_div]
      apply div_le_div_of_nonneg_right _ (add_nonneg zero_le_one (mul_nonneg hf.1.le ht))
      have hqD : f*Q ≤ f*Q/D := (le_div_iff₀ hD).mpr (mul_le_of_le_one_right (mul_nonneg hf.1.le hQ) hD₁)
      linarith only [hqD]
    have H := Closing.alpha_one_comparison (m₂ := m₂) (X := X) hδ ⟨hs,hs'⟩ hc hf hm₁ hγcap
    apply H _ _ _ _ _ _ _
    · simpa only [e,q,ite_true,Q,hVi',b,h,hω',mul_assoc] using he
    · simpa only [e,q,ite_true,Q,hVi',b,h,hω',D,mul_assoc] using heD
    · simpa only [t,e,q,ite_true,Q,hVi',b,h,hω',D,mul_assoc] using hGamma
    · simpa only [b,h,hω',mul_assoc] using hX
    · simpa only [w,b,h,hω',mul_assoc] using hM
    · simpa only [w,b,h,hω',mul_assoc] using hU'
    · simpa only [E,w,b,h,hω',D,mul_assoc] using hE

end Chord.AnalyticKernel
