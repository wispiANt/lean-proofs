module

import all Mathlib.Basic.Real.Basic
public import Chord.ClosingOne
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Fin
public import Chord.ClosingUse
public import Chord.ChordClosingMeanBounds

@[expose] public section

open Set Chord.RationalBounds

namespace Chord.Closing

private theorem evalLiteral (v : Fin 3 → ℝ) (n : ℕ) [n.AtLeastTwo] :
    Expr.eval v (OfNat.ofNat n) = (n : ℝ) := by
  change ((n : ℚ) : ℝ) = _
  push_cast <;> rfl

private theorem evalAdd (v : Fin 3 → ℝ) (a b : Expr) :
    Expr.eval v (a+b) = a.eval v+b.eval v := rfl

private theorem evalSub (v : Fin 3 → ℝ) (a b : Expr) :
    Expr.eval v (a-b) = a.eval v-b.eval v := by
  rw [sub_eq_add_neg]
  rfl

private theorem evalMul (v : Fin 3 → ℝ) (a b : Expr) :
    Expr.eval v (a*b) = a.eval v*b.eval v := rfl

private theorem evalDiv (v : Fin 3 → ℝ) (a b : Expr) :
    Expr.eval v (a/b) = a.eval v/b.eval v := by
  rw [div_eq_mul_inv]
  rfl

private theorem evalNeg (v : Fin 3 → ℝ) (a : Expr) :
    Expr.eval v (-a) = -a.eval v := rfl

attribute [local simp] evalLiteral evalAdd evalSub evalMul evalDiv evalNeg

set_option maxHeartbeats 900000 in
theorem alpha_one_comparison {δ s c f m₁ m₂ γ X : ℝ}
    (hδ : δ ∈ Icc (2/3 : ℝ) 1) (hs : s ∈ Ioc (0 : ℝ) ((1+δ)/7))
    (hc : c ∈ Icc (1 : ℝ) (11/10)) (hf : f ∈ Ioo (0 : ℝ) 1)
    (hm₁ : 0 ≤ m₁) (hγcap : γ ≤ 1/(1-f)) :
    let ω := 1/(1+δ)
    let b := c*s*ω
    let w := s+b
    let D := 1-2*s-b
    let V := (1+δ)*(1-s)
    let Q := (δ-s)*c/(2*V)
    let e := f*(1-b)-2*s-(1-f)*f*Q
    let t := c*e/V
    let l := -(38/100)+472/1000*δ+155/1000*s-317/1000*b
    0 ≤ e → e ≤ D →
    ((1-b)/D+f*Q-t)/(1+f*t) ≤ γ →
    X = (c-1)/b+(1-f)*m₂+f*m₁ →
    458/1000-(23/100)*δ-(8/100)*w ≤ m₁ →
    m₂ ≤ 39/100-(2/100)*δ+(11/100)*w →
    (0 < l → l*D/(w*(1-w)) ≤ X) →
    m₂-m₁ ≤ γ*X := by
  intro ω b w D V Q e t l he heD hγ hX hmlo hmhi hE
  let r := c*D/V
  let M := 458/1000-(23/100)*δ-(8/100)*w
  let U := 39/100-(2/100)*δ+(11/100)*w
  let N := (1-b)/D+Q-r
  let v : Fin 3 → ℝ := ![δ,s,c-1]
  have hδ₁ : 0 < 1+δ := by linarith only [hδ.1]
  have hω : 0 < ω := div_pos zero_lt_one hδ₁
  have hc₀ : 0 < c := zero_lt_one.trans_le hc.1
  have hs₂ : s ≤ 2/7 := by linarith only [hs.2,hδ.2]
  have hss : s ≤ δ := by linarith only [hs₂,hδ.1]
  have hV : 0 < V := mul_pos hδ₁ (by linarith only [hs₂])
  have hb : 0 < b := mul_pos (mul_pos hc₀ hs.1) hω
  have hb' : b ≤ 11/70 := by
    have h : s/(1+δ) ≤ (1/7 : ℝ) := (div_le_iff₀ hδ₁).mpr (by linarith only [hs.2])
    have hn := mul_le_mul hc.2 h (div_nonneg hs.1.le hδ₁.le) (by norm_num)
    unfold b ω
    rw [← mul_div_assoc]
    norm_num at hn
    simpa only [mul_div_assoc, mul_one] using hn
  have hW₀ : 0 < w := add_pos hs.1 hb
  have hW₁ : w < 1 := by unfold w; linarith only [hb',hs₂]
  have hD : 0 < D := by unfold D; linarith only [hb',hs₂]
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hc₀.le he) hV.le
  have htr : t ≤ r := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left heD hc₀.le) hV.le
  have hr : 0 ≤ r := ht.trans htr
  have hnum : N ≤ (1-b)/D+f*Q-t := by
    exact chord_gamma_alpha_one_numerator (a := 2*s) (b := b) (c := c) (f := f)
      (V := V) (d₀ := δ) (s := s) hc₀.le hf.1.le hf.2.le hV hss
        (by linarith only [hδ.2,hs.1,hb'])
  have hv : inside (root .one) v := by
    intro i
    fin_cases i
    · change (↑(21/32 : ℚ) : ℝ) ≤ δ ∧ δ ≤ ↑(1 : ℚ)
      push_cast
      exact ⟨by linarith only [hδ.1], hδ.2⟩
    · change (↑(0 : ℚ) : ℝ) ≤ s ∧ s ≤ ↑(11/32 : ℚ)
      push_cast
      exact ⟨hs.1.le, by linarith only [hs₂]⟩
    · change (↑(0 : ℚ) : ℝ) ≤ c-1 ∧ c-1 ≤ ↑(7/64 : ℚ)
      push_cast
      exact ⟨by linarith only [hc.1], by linarith only [hc.2]⟩
  have hdom : ¬(outside .one).eval v := by
    simpa [outside,parameters,Expr.eval,Claim.eval,Case.first,v,add_comm δ 1] using
      (not_lt.mpr hs.2 : ¬ (1+δ)/7 < s)
  have hcheck := closingOne hv hdom
  have hec : 1+(c-1) = c := by ring
  have hparB : (parameters .one).b.eval v = b := by
    simp [parameters,Expr.eval,v,Case.first,b,ω,hec,add_comm δ 1]
  have hparW : (parameters .one).vh.eval v = w := by
    simp [parameters,Expr.eval,v,Case.first,w,b,ω,hec,add_comm δ 1]
  have hparG : (parameters .one).gap.eval v = D := by
    simp [parameters,Expr.eval,v,Case.first,D,b,ω,hec,add_comm δ 1] <;> ring
  have hparK : (parameters .one).k.eval v = c-1 := by
    simp [parameters,Expr.eval,v,Case.first]
  have hparR : (parameters .one).r.eval v = r := by
    simp [parameters,Expr.eval,v,Case.first,r,V,D,b,ω,hec,add_comm δ 1,div_eq_mul_inv] <;>
      ring <;> simp
  have hnumEval : (bounds .one).numerator.eval v = N := by
    simp [bounds,hparB,hparG,hparR,parameters,Expr.eval,v,Case.first,N,Q,V,r,D,b,ω,hec,add_comm δ 1,
      div_eq_mul_inv] <;> ring <;> simp
  have hN : 0 < N := by
    have h := hcheck.1
    change 0 < (bounds .one).numerator.eval v at h
    rwa [hnumEval] at h
  have hγ' : N/(1+r) ≤ γ := by
    apply le_trans _ hγ
    have hden : 0 < 1+f*t := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hf.1.le ht)
    have hden' : 1+f*t ≤ 1+r := by
      have h := (mul_le_of_le_one_left ht hf.2.le).trans htr
      linarith only [h]
    exact (div_le_div_of_nonneg_left hN.le hden hden').trans
      (div_le_div_of_nonneg_right hnum hden.le)
  have hγ₀ : 0 < γ := (div_pos hN (add_pos_of_pos_of_nonneg zero_lt_one hr)).trans_le hγ'
  have hX₀ : (1-f)*m₂ ≤ X := by
    rw [hX]
    linarith only [div_nonneg (sub_nonneg.mpr hc.1) hb.le, mul_nonneg hf.1.le hm₁]
  have hM : M ≤ m₁ := hmlo
  have hU : m₂ ≤ U := hmhi
  by_cases hdiff : m₁ < m₂
  · have hbase : M+(c-1)/b ≤ X ∧ 0 ≤ X := by
      have hmean := mul_le_mul_of_nonneg_left hdiff.le (sub_nonneg.mpr hf.2.le)
      rw [hX]
      exact ⟨by nlinarith only [hM,hmean],by
        have hk := div_nonneg (sub_nonneg.mpr hc.1) hb.le
        nlinarith only [hm₁,hmean,hk]⟩
    have hγeval : (bounds .one).gamma.eval v = N/(1+r) := by
      change (((bounds .one).numerator/(1+(parameters .one).r)).eval v) = _
      rw [evalDiv,hnumEval,evalAdd,hparR]
      norm_num [Expr.eval]
    have hMeval : (bounds .one).mLower.eval v = M := by
      simp [bounds,parameters,Expr.eval,v,Case.first,M,w,b,ω,hec,add_comm δ 1]
    have hDiffEval : (bounds .one).difference.eval v = U-M := by
      simp [bounds,parameters,Expr.eval,v,Case.first,U,M,w,b,ω,hec,add_comm δ 1]
    have hLEval : (bounds .one).eLower.eval v = l := by
      simp [bounds,parameters,Expr.eval,v,Case.first,l,b,ω,hec,add_comm δ 1]
    have hcheck' := compare_positive_difference hcheck γ X (m₂-m₁)
      (by rwa [hparG]) (by rwa [hparB])
      (by rw [hparK]; exact sub_nonneg.mpr hc.1) (by rwa [hparR])
      (by rw [hparW]; exact mul_pos hW₀ (sub_pos.mpr hW₁))
      (by rw [hγeval]; change N/(1+r) ≤ γ*1; simpa only [mul_one] using hγ')
      (by rw [hDiffEval]; linarith only [hU,hM])
      (by intro _; rwa [hMeval,hparK,hparB])
      (by simpa only [hLEval,hparG,hparW] using hE)
    exact (hcheck'.2 (sub_pos.mpr hdiff)).le
  · exact compare_nonpositive_difference hγ₀.le (sub_pos.mpr hf.2) hγcap hm₁ (le_of_not_gt hdiff) hX₀

end Chord.Closing
