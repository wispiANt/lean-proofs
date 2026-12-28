module

import all Mathlib.Basic.Real.Basic
public import Chord.ClosingTwo
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Fin
public import Chord.ClosingUse
public import Chord.ChordClosingMeanBounds

@[expose] public section

open Set
open Chord.RationalBounds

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

theorem alpha_two_comparison {δ s c ω f m₁ m₂ γ X : ℝ}
    (hδ : δ ∈ Icc (2/3 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) (1/3))
    (hc : c ∈ Icc (1 : ℝ) (11/10)) (hω : ω ∈ Ioc (0 : ℝ) (1/(2+δ)))
    (hf : f ∈ Ioo (0 : ℝ) 1) (hm₁ : 0 ≤ m₁) (hγcap : γ ≤ 1/(1-f)) :
    let b := c*s*ω
    let w := s+b
    let D := 1-2*s-b
    let e := f*(1-b)-2*s
    let t := c*e*ω/(1-s)
    let l := -(38/100)+472/1000*δ+155/1000*s-317/1000*b
    0 ≤ e → e ≤ D →
    γ = ((1-b)/D-t)/(1+f*t) →
    X = (c-1)/b+(1-f)*m₂+f*m₁ →
    458/1000-(23/100)*δ-(8/100)*w ≤ m₁ →
    m₂ ≤ 39/100-(2/100)*δ+(11/100)*w →
    (0 < l → l*D/(w*(1-w)) ≤ X) →
    m₂-m₁ ≤ γ*X := by
  intro b w D e t l he heD hγ hX hmlo hmhi hE
  let η := 1/(2+δ)
  let B := c*s*η
  let W := s+B
  let G := 1-2*s-B
  let r := c*η*G/(1-s)
  let L := -(38/100)+472/1000*δ+155/1000*s-317/1000*B
  let M := 458/1000-(23/100)*δ-(8/100)*W
  let U := 39/100-(2/100)*δ+(11/100)*W
  let N := 1+2*s/(1-2*s)-r
  let v : Fin 3 → ℝ := ![δ,s,c-1]
  have hc₀ : 0 < c := zero_lt_one.trans_le hc.1
  have hη : 0 < η := hω.1.trans_le hω.2
  have hb : 0 < b := mul_pos (mul_pos hc₀ hs.1) hω.1
  have hB : b ≤ B := mul_le_mul_of_nonneg_left hω.2 (mul_nonneg hc₀.le hs.1.le)
  have hη' : η ≤ 3/8 := (div_le_iff₀ (by linarith only [hδ.1] : 0 < 2+δ)).mpr
    (by linarith only [hδ.1])
  have hB' : B ≤ (33/80)*s := by
    have hmul := mul_le_mul hc.2 hη' hη.le (by norm_num : (0 : ℝ) ≤ 11/10)
    have h := mul_le_mul_of_nonneg_right hmul hs.1.le
    unfold B
    nlinarith only [h]
  have hW : w ≤ W := add_le_add_right hB s
  have hW₀ : 0 < w := add_pos hs.1 hb
  have hW₁ : W < 1/2 := by unfold W; linarith only [hB', hs.2]
  have hG : 0 < G := by unfold G; change W < 1/2 at hW₁; dsimp [W] at hW₁; linarith only [hW₁,hB',hs.2]
  have hGD : G ≤ D := by unfold G D; linarith only [hB]
  have hD := hG.trans_le hGD
  have hs₁ : 0 < 1-s := by linarith only [hs.2]
  have hDω : D*ω ≤ G*η := by
    have hsign : 0 ≤ 1-2*s-b-B := by
      change w ≤ W at hW
      dsimp [w,W] at hW hW₁
      linarith only [hW,hW₁]
    have h := mul_nonneg (sub_nonneg.mpr hω.2) hsign
    unfold D G b B at *
    nlinarith only [h]
  have ht : 0 ≤ t := div_nonneg (mul_nonneg (mul_nonneg hc₀.le he) hω.1.le) hs₁.le
  have htr : t ≤ r := by
    have h := (mul_le_mul_of_nonneg_right heD hω.1.le).trans hDω
    unfold t r
    apply div_le_div_of_nonneg_right _ hs₁.le
    simpa only [mul_assoc, mul_comm G η] using mul_le_mul_of_nonneg_left h hc₀.le
  have hr : 0 ≤ r := ht.trans htr
  have hnum : N ≤ (1-b)/D-r := by
    simpa only [N,D] using
      chord_gamma_alpha_two_numerator (a := 2*s) (z := r) (r := r)
        (mul_nonneg (by norm_num) hs.1.le) hb.le hD le_rfl
  have hv : inside (root .two) v := by
    intro i
    fin_cases i
    · change (↑(21/32 : ℚ) : ℝ) ≤ δ ∧ δ ≤ ↑(1 : ℚ)
      push_cast
      exact ⟨by linarith only [hδ.1], hδ.2⟩
    · change (↑(0 : ℚ) : ℝ) ≤ s ∧ s ≤ ↑(11/32 : ℚ)
      push_cast
      exact ⟨hs.1.le, by linarith only [hs.2]⟩
    · change (↑(0 : ℚ) : ℝ) ≤ c-1 ∧ c-1 ≤ ↑(7/64 : ℚ)
      push_cast
      exact ⟨by linarith only [hc.1], by linarith only [hc.2]⟩
  have hdom : ¬(outside .two).eval v := by
    simpa [outside,parameters,Expr.eval,Claim.eval,Case.first,v,div_eq_mul_inv] using
      (not_le.mpr hs.2 : ¬ (1/3 : ℝ) ≤ s)
  have hcheck := closingTwo hv hdom
  have hec : 1+(c-1) = c := by ring
  have hparB : (parameters .two).b.eval v = B := by
    simp [parameters,Expr.eval,v,Case.first,B,η,hec,add_comm δ 2,div_eq_mul_inv]
  have hparW : (parameters .two).vh.eval v = W := by
    simp [parameters,Expr.eval,v,Case.first,W,B,η,hec,add_comm δ 2,div_eq_mul_inv]
  have hparG : (parameters .two).gap.eval v = G := by
    simp [parameters,Expr.eval,v,Case.first,G,B,η,hec,add_comm δ 2,div_eq_mul_inv] <;> ring <;> simp
  have hparK : (parameters .two).k.eval v = c-1 := by
    simp [parameters,Expr.eval,v,Case.first]
  have hnumEval : (bounds .two).numerator.eval v = N := by
    simp [bounds,parameters,Expr.eval,v,Case.first,N,r,G,B,η,hec,add_comm δ 2,div_eq_mul_inv] <;> ring <;> simp
  have hN : 0 < N := by
    have h := hcheck.1
    change 0 < (bounds .two).numerator.eval v at h
    rwa [hnumEval] at h
  have hγ' : N/(1+r) ≤ γ := by
    rw [hγ]
    simpa only [mul_one] using chord_gamma_lower_of_quotient (D := 1) hf.1.le hf.2.le ht htr zero_le_one hN.le
      (by simpa only [mul_one] using hnum)
  have hγ₀ : 0 < γ := (div_pos hN (by positivity)).trans_le hγ'
  by_cases hdiff : m₁ < m₂
  · have hM : M ≤ m₁ := by
      unfold M
      nlinarith only [hmlo,hW]
    have hU : m₂ ≤ U := by
      unfold U
      nlinarith only [hmhi,hW]
    have hL : L ≤ l := by
      unfold L l
      linarith only [hB]
    have hWprod : w*(1-w) ≤ W*(1-W) := by
      have h := mul_nonneg (sub_nonneg.mpr hW)
        (show 0 ≤ 1-W-w by linarith only [hW₁,hW])
      nlinarith only [h]
    have hbase : M+(c-1)/B ≤ X ∧ 0 ≤ X := by
      have hκ : 0 ≤ c-1 := sub_nonneg.mpr hc.1
      have hfrac := div_le_div_of_nonneg_left hκ hb hB
      have hmean := mul_le_mul_of_nonneg_left hdiff.le (sub_nonneg.mpr hf.2.le)
      rw [hX]
      exact ⟨by nlinarith only [hM,hfrac,hmean],by
        have hpos := div_nonneg hκ hb.le
        nlinarith only [hm₁,hmean,hpos]⟩
    have he' : 0 < L → L*G/(W*(1-W)) ≤ X := by
      intro hpos
      have hw : 0 < w*(1-w) := mul_pos hW₀ (by linarith only [hW,hW₁])
      exact ((div_le_div_of_nonneg_left (mul_nonneg hpos.le hG.le) hw hWprod).trans
        (div_le_div_of_nonneg_right (mul_le_mul hL hGD hG.le (hpos.le.trans hL)) hw.le)).trans
          (hE (hpos.trans_le hL))
    have hγeval : (bounds .two).gamma.eval v = N/(1+r) := by
      simp [bounds,parameters,Expr.eval,v,Case.first,N,r,G,B,η,hec,add_comm δ 2,div_eq_mul_inv] <;> ring <;> simp
    have hMeval : (bounds .two).mLower.eval v = M := by
      simp [bounds,parameters,Expr.eval,v,Case.first,M,W,B,η,hec,add_comm δ 2,div_eq_mul_inv]
    have hDiffEval : (bounds .two).difference.eval v = U-M := by
      simp [bounds,parameters,Expr.eval,v,Case.first,U,M,W,B,η,hec,add_comm δ 2,div_eq_mul_inv]
    have hLEval : (bounds .two).eLower.eval v = L := by
      simp [bounds,parameters,Expr.eval,v,Case.first,L,B,η,hec,add_comm δ 2,div_eq_mul_inv]
    have hparR : (parameters .two).r.eval v = r := by
      simp [parameters,Expr.eval,v,Case.first,r,G,B,η,hec,add_comm δ 2,div_eq_mul_inv] <;> ring <;> simp
    have hcheck' := compare_positive_difference hcheck γ X (m₂-m₁)
      (by rwa [hparG]) (by rw [hparB]; exact hb.trans_le hB)
      (by rw [hparK]; exact sub_nonneg.mpr hc.1) (by rwa [hparR])
      (by rw [hparW]; exact mul_pos (hW₀.trans_le hW) (by linarith only [hW₁]))
      (by rw [hγeval]; change N/(1+r) ≤ γ*1; simpa only [mul_one] using hγ')
      (by rw [hDiffEval]; linarith only [hU,hM])
      (by intro _; rwa [hMeval,hparK,hparB])
      (by rw [hLEval,hparG,hparW]; exact he')
    exact (hcheck'.2 (sub_pos.mpr hdiff)).le
  · apply compare_nonpositive_difference hγ₀.le (sub_pos.mpr hf.2) hγcap hm₁ (le_of_not_gt hdiff)
    rw [hX]
    linarith only [div_nonneg (sub_nonneg.mpr hc.1) hb.le, mul_nonneg hf.1.le hm₁]

end Chord.Closing
