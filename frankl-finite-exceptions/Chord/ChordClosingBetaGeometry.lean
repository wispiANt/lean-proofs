module

public import Chord.ChordClosingBeta
public import Chord.ChordClosingGammaApplications

@[expose] public section

/-! Apply the three unit-deficit scalar certificates to the finite
geometry and the exact reciprocal interpolation coefficient. -/

open Set

namespace Chord.AnalyticKernel

theorem chord_closing_beta_from_geometry {s ω c f m₁ m₂ γ X : ℝ}
    (hs : 0 < s) (hω : 0 < ω) (hc : c ∈ Icc (91/100) (11/10))
    (hf : f ∈ Ioo 0 1) (hm₁ : 0 ≤ m₁) (hγcap : γ ≤ 1/(1-f))
    (hOmegaAbove : 1 ≤ c → ω ≤ 17/32) (hOmegaBelow : c < 1 → ω ≤ 1/2) :
    let h := s*ω
    let b := c*h
    let w := s+b
    let D := 1-2*s-b
    let e := f*(1-b)-2*s
    let t := c*ω*e/(1-s)
    let δ₀ := 1-f*(c-1)
    let δ₁ := 1+(1-f)*(c-1)
    let E := -(38/100)+472/1000*δ₀+155/1000*s-317/1000*b
    h ≤ 1/7 → w ≤ 1/2 → f*(1+h) > 2*(s+f*b) →
    (1 ≤ c → 0 ≤ e) →
    γ = (if 0 ≤ e then ((1-b)/D-t)/(1+f*t) else 1/(1-f)) →
    X = (c-1)/b+(1-f)*m₂+f*m₁ →
    458/1000-(23/100)*δ₀-(8/100)*w ≤ m₁ →
    m₂ ≤ 39/100-(2/100)*min δ₁ 1+(11/100)*w →
    (0 < E → E*D/(w*(1-w)) ≤ X) →
    m₂-m₁ ≤ γ*X := by
  intro h b w D e t δ₀ δ₁ E hh hw hfmu hepos hγ hX hm₁' hm₂' hE
  have hc₀ : 0 < c := (by norm_num : (0 : ℝ) < 91/100).trans_le hc.1
  have hb : 0 < b := mul_pos hc₀ (mul_pos hs hω)
  have hw₀ : 0 < w := add_pos hs hb
  have hs₁ : s < 1/2 := by dsimp [w] at hw; linarith only [hw,hb]
  have hD : 0 < D := by dsimp [D,w] at *; linarith only [hw,hb]
  have hD₁ : D ≤ 1-s := by unfold D; linarith only [hs,hb]
  have hDb : b ≤ D := by dsimp [D,w] at *; linarith only [hw]
  have heD : e ≤ D := by
    have h := mul_nonneg (sub_nonneg.mpr hf.2.le) (show 0 ≤ 1-b by linarith only [hw,hs])
    dsimp [D,e]
    linarith only [h]
  have hwide : s*(1+(91/100)*ω) ≤ 1/2 := by
    have ht := mul_le_mul_of_nonneg_right hc.1 (mul_nonneg hs.le hω.le)
    dsimp [w,b,h] at hw
    nlinarith only [ht,hw]
  have hEweak (z : ℝ) (hz : z ≤ δ₀) :
      0 < -(38/100)+472/1000*z+155/1000*s-317/1000*b →
      (-(38/100)+472/1000*z+155/1000*s-317/1000*b)*D/(w*(1-w)) ≤ X := by
    intro hz₀
    have hez : -(38/100)+472/1000*z+155/1000*s-317/1000*b ≤ E := by
      unfold E
      linarith only [hz]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hez hD.le)
      (mul_nonneg hw₀.le (by linarith only [hw]))).trans (hE (hz₀.trans_le hez))
  let r := c*ω*D/(1-s)
  have hGammaPositive (he : 0 ≤ e) : (1-b-r*D)/(1+r) ≤ γ*D := by
    have hs₀ : 0 < 1-s := by linarith only [hs₁]
    have ht : 0 ≤ t := div_nonneg (by positivity) hs₀.le
    have htr : t ≤ r := by
      unfold t r
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left heD (mul_nonneg hc₀.le hω.le)) hs₀.le
    have hr : r ≤ c*ω := by
      apply (div_le_iff₀ hs₀).mpr
      exact mul_le_mul_of_nonneg_left hD₁ (mul_nonneg hc₀.le hω.le)
    have hωcap : ω ≤ 17/32 := by
      by_cases hc₁ : 1 ≤ c
      · exact hOmegaAbove hc₁
      · exact (hOmegaBelow (lt_of_not_ge hc₁)).trans (by norm_num)
    have hr₀ : 0 ≤ r := ht.trans htr
    have hr₁ : r ≤ 187/320 := hr.trans (by
      have hn := mul_le_mul hc.2 hωcap hω.le (by norm_num)
      norm_num at hn ⊢
      exact hn)
    have hrd : r*D ≤ 187/320 := (mul_le_of_le_one_right hr₀ (by linarith only [hD₁,hs])).trans hr₁
    have hnum : 0 ≤ 1-b-r*D := by
      have hb₁ : b ≤ 11/70 := by
        have hn := mul_le_mul hc.2 hh (mul_nonneg hs.le hω.le) (by norm_num)
        norm_num at hn ⊢
        exact hn
      linarith only [hb₁,hrd]
    exact chord_closing_gamma_unit_lower hD ⟨hf.1.le,hf.2.le⟩ ht htr hnum
      (hγ.trans (ite_eq_left he))
  by_cases hc₁ : 1 ≤ c
  · let k := c-1
    have hk : k ∈ Icc (0 : ℝ) (7/64) := by unfold k; exact ⟨by linarith only [hc₁],by linarith only [hc.2]⟩
    have hc' : 1+k = c := by unfold k; ring
    have hδ₀ : 1-k ≤ δ₀ := by
      unfold δ₀ k
      nlinarith only [mul_nonneg (sub_nonneg.mpr hf.2.le) (sub_nonneg.mpr hc₁)]
    have hδ₁ : (1 : ℝ) ≤ δ₁ := by unfold δ₁; linarith only [mul_nonneg (sub_nonneg.mpr hf.2.le) (sub_nonneg.mpr hc₁)]
    have hM : 458/1000-(23/100)-(8/100)*w ≤ m₁ := by
      have h : δ₀ ≤ 1 := by unfold δ₀; nlinarith only [mul_nonneg hf.1.le (sub_nonneg.mpr hc₁)]
      linarith only [h,hm₁']
    have hU : m₂ ≤ 39/100-(2/100)+(11/100)*w := by simpa only [min_eq_right hδ₁,mul_one] using hm₂'
    have H := Closing.beta_comparison true false (m₂ := m₂) (X := X) ⟨hs,hs₁.le⟩ ⟨hω,hOmegaAbove hc₁⟩ hk hf hm₁ hh hwide hγcap
    simp only [Bool.true_or,ite_true,hc'] at H
    have hD' : 0 < 1-2*s-c*s*ω := by simpa only [b,h,mul_assoc] using hD
    apply H hD' _ _ _ _ _
    · simpa only [r,b,h,D,mul_assoc] using hGammaPositive (hepos hc₁)
    · simpa only [b,h,mul_assoc] using hX
    · simpa only [w,b,h,mul_assoc,mul_one,one_mul] using hM
    · simpa only [w,b,h,mul_assoc,mul_one,one_mul] using hU
    · simpa only [w,b,h,D,mul_assoc] using hEweak (1-k) hδ₀
  · have hc₁' := lt_of_not_ge hc₁
    let k := 1-c
    have hk : k ∈ Icc (0 : ℝ) (3/32) := by unfold k; exact ⟨by linarith only [hc₁'],by linarith only [hc.1]⟩
    have hc' : 1-k = c := by unfold k; ring
    have hδ₀ : 1 ≤ δ₀ := by unfold δ₀; nlinarith only [mul_nonpos_of_nonneg_of_nonpos hf.1.le (sub_nonpos.mpr hc₁'.le)]
    have hδ₀' : δ₀ ≤ 1+k := by unfold δ₀ k; nlinarith only [mul_nonneg (sub_nonneg.mpr hf.2.le) (sub_nonneg.mpr hc₁'.le)]
    have hδ₁ : 1-k ≤ min δ₁ 1 := by
      apply le_min _ (sub_le_self _ hk.1)
      rw [hc']
      unfold δ₁
      nlinarith only [mul_nonneg hf.1.le (sub_nonneg.mpr hc₁'.le)]
    have hM : 458/1000-(23/100)*(1+k)-(8/100)*w ≤ m₁ := by linarith only [hδ₀',hm₁']
    have hU : m₂ ≤ 39/100-(2/100)*(1-k)+(11/100)*w := by linarith only [hδ₁,hm₂']
    have hD' : 0 < 1-2*s-c*s*ω := by simpa only [b,h,mul_assoc] using hD
    by_cases he : 0 ≤ e
    · have H := Closing.beta_comparison false false (m₂ := m₂) (X := X) ⟨hs,hs₁.le⟩ ⟨hω,hOmegaBelow hc₁'⟩ hk hf hm₁ hh hwide hγcap
      simp only [Bool.false_eq_true,ite_false,Bool.not_false,Bool.false_or,ite_true,hc'] at H
      apply H hD' _ _ _ _ _
      · simpa only [r,b,h,D,mul_assoc] using hGammaPositive he
      · simpa only [b,h,mul_assoc] using hX
      · simpa only [w,b,h,mul_assoc] using hM
      · simpa only [w,b,h,mul_assoc,hc'] using hU
      · simpa only [w,b,h,D,mul_assoc,one_mul] using hEweak 1 hδ₀
    · have hΓ := chord_gamma_zero_branch hc₀ hc₁'.le hf.1.le hf.2 (rfl : b = c*h)
        (by linarith only [hs₁]) hDb (by linarith only [hfmu]) (le_of_not_ge he)
      have hΓ' : 1-b-k/(1-k) ≤ γ*D := by
        rw [hγ,ite_eq_right he]
        simpa only [k,hc',D,div_eq_mul_inv,one_mul,mul_comm] using hΓ
      have H := Closing.beta_comparison false true (m₂ := m₂) (X := X) ⟨hs,hs₁.le⟩ ⟨hω,hOmegaBelow hc₁'⟩ hk hf hm₁ hh hwide hγcap
      simp only [Bool.false_eq_true,ite_false,Bool.not_true,Bool.false_or,hc'] at H
      apply H hD' _ _ _ _ _
      · simpa only [b,h,D,mul_assoc,hc'] using hΓ'
      · simpa only [b,h,mul_assoc] using hX
      · simpa only [w,b,h,mul_assoc] using hM
      · simpa only [w,b,h,mul_assoc,hc'] using hU
      · simpa only [w,b,h,D,mul_assoc,one_mul] using hEweak 1 hδ₀

end Chord.AnalyticKernel
