module

import all Mathlib.Basic.Real.Basic
public import Chord.ClosingAbove
public import Chord.ClosingBelow
public import Chord.ClosingZero
public import Chord.ClosingUse
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Fin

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
theorem beta_comparison (above zero : Bool) {s ω k f m₁ m₂ γ X : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) (1/2))
    (hω : ω ∈ Ioc (0 : ℝ) (if above then 17/32 else 1/2))
    (hk : k ∈ Icc (0 : ℝ) (if above then 7/64 else 3/32))
    (hf : f ∈ Ioo (0 : ℝ) 1) (hm₁ : 0 ≤ m₁)
    (hh : s*ω ≤ 1/7) (hwidth : s*(1+(91/100)*ω) ≤ 1/2)
    (hγcap : γ ≤ 1/(1-f)) :
    let c := if above then 1+k else 1-k
    let b := c*s*ω
    let w := s+b
    let D := 1-2*s-b
    let r := c*ω*D/(1-s)
    let L := -(38/100)+472/1000*(if above then 1-k else 1)+155/1000*s-317/1000*b
    let M := 458/1000-(23/100)*(if above then 1 else 1+k)-(8/100)*w
    let U := 39/100-(2/100)*(if above then 1 else 1-k)+(11/100)*w
    0 < D →
    (if above || !zero then (1-b-r*D)/(1+r) else 1-b-k/(1-k)) ≤ γ*D →
    X = (c-1)/b+(1-f)*m₂+f*m₁ → M ≤ m₁ → m₂ ≤ U →
    (0 < L → L*D/(w*(1-w)) ≤ X) →
    m₂-m₁ ≤ γ*X := by
  intro c b w D r L M U hD hγ hX hM hU hE
  let case := if above then Case.above else if zero then .zero else .below
  let v : Fin 3 → ℝ := ![s,ω,k]
  have hc : 0 < c := by
    have h₁ := hk.1
    have h₂ := hk.2
    cases above <;> simp only [c,Bool.false_eq_true,ite_false,ite_true] at h₂ ⊢ <;>
      linarith only [h₁,h₂]
  have hb : 0 < b := mul_pos (mul_pos hc hs.1) hω.1
  have hw₀ : 0 < w := add_pos hs.1 hb
  have hw₁ : w < 1 := by
    dsimp only [w] at *
    dsimp only [D] at hD
    linarith only [hD,hs.1]
  have hr : 0 ≤ r :=
    div_nonneg (mul_nonneg (mul_nonneg hc.le hω.1.le) hD.le) (by linarith only [hs.2])
  have hv : inside (root case) v := by
    cases above <;> cases zero <;> intro i <;> fin_cases i <;>
      norm_num [case,root,Case.first,v] <;>
      first | exact ⟨hs.1.le,hs.2⟩ | exact ⟨hω.1.le,hω.2⟩ | exact hk
  have hparB : (parameters case).b.eval v = b := by
    cases above <;> cases zero <;> simp [case,parameters,Expr.eval,v,Case.first,b,c]
  have hparW : (parameters case).vh.eval v = w := by
    cases above <;> cases zero <;> simp [case,parameters,Expr.eval,v,Case.first,w,b,c]
  have hparG : (parameters case).gap.eval v = D := by
    cases above <;> cases zero <;> simp [case,parameters,Expr.eval,v,Case.first,D,b,c] <;> ring
  have hparK : (parameters case).k.eval v = k := by
    cases above <;> cases zero <;> simp [case,parameters,Expr.eval,v,Case.first]
  have hparR : (parameters case).r.eval v = r := by
    cases above <;> cases zero <;> simp [case,parameters,Expr.eval,v,Case.first,r,D,b,c,div_eq_mul_inv] <;>
      ring <;> simp
  have hdom : ¬(outside case).eval v := by
    have h₃ : w+s < 1 := by
      dsimp only [w,D] at *
      linarith only [hD]
    cases above <;> cases zero <;>
      simpa [case,outside,parameters,Expr.eval,Claim.eval,v,Case.first,w,b,c] using
        And.intro hh (And.intro hwidth h₃)
  have hcheck : (conclusion case).eval v := by
    cases above
    · cases zero
      · exact closingBelow hv hdom
      · exact closingZero hv hdom
    · exact closingAbove hv hdom
  have hME : (bounds case).mLower.eval v = M := by
    cases above <;> cases zero <;> simp [case,bounds,parameters,Expr.eval,v,Case.first,M,w,b,c]
  have hDE : (bounds case).difference.eval v = U-M := by
    cases above <;> cases zero <;> simp [case,bounds,parameters,Expr.eval,v,Case.first,U,M,w,b,c]
  have hLE : (bounds case).eLower.eval v = L := by
    cases above <;> cases zero <;> simp [case,bounds,parameters,Expr.eval,v,Case.first,L,b,c]
  have hγE : (bounds case).gamma.eval v ≤ γ*D := by
    cases above <;> cases zero <;>
      simp [case,bounds,parameters,Expr.eval,v,Case.first,r,D,b,c,div_eq_mul_inv] at hγ ⊢ <;>
      convert hγ using 1 <;> ring <;> simp
  have hEC : 0 < (bounds case).eLower.eval v →
      (bounds case).eLower.eval v * (parameters case).gap.eval v /
        ((parameters case).vh.eval v*(1-(parameters case).vh.eval v)) ≤ X := by
    simpa only [hLE,hparG,hparW] using hE
  have hγ₀ : 0 < γ := by
    have hn : 0 < (bounds case).numerator.eval v := hcheck.1
    have hg : 0 < (bounds case).gamma.eval v := by
      have h : 0 < 1+(parameters case).r.eval v := by rw [hparR]; linarith only [hr]
      cases above <;> cases zero
      · exact div_pos hn h
      · exact hn
      · exact div_pos hn h
      · exact div_pos hn h
    exact pos_of_mul_pos_left (hg.trans_le hγE) hD.le
  by_cases hdiff : m₁ < m₂
  · have hc' : 0 < γ ∧ (0 < m₂-m₁ → m₂-m₁ < γ*X) := by
      apply compare_positive_difference hcheck γ X (m₂-m₁)
      · rwa [hparG]
      · rwa [hparB]
      · rw [hparK]; exact hk.1
      · rwa [hparR]
      · rw [hparW]
        exact mul_pos hw₀ (sub_pos.mpr hw₁)
      · rw [← hparG] at hγE
        cases above <;> cases zero <;> exact hγE
      · rw [hDE]
        linarith only [hU,hM]
      · intro habove
        change (case.first || decide (case = .above)) = true at habove
        have hab : above = true := by cases above <;> cases zero <;> simp [case,Case.first] at habove ⊢
        have hd := mul_le_mul_of_nonneg_left hdiff.le (sub_nonneg.mpr hf.2.le)
        have hk₁ := div_nonneg hk.1 hb.le
        rw [hME,hparK,hparB,hX,show c-1=k by simp [c,hab]]
        exact ⟨by nlinarith only [hM,hd],by nlinarith only [hm₁,hd,hk₁]⟩
      · exact hEC
    exact (hc'.2 (sub_pos.mpr hdiff)).le
  · have hn := sub_nonpos.mpr (le_of_not_gt hdiff)
    cases above
    · have hb' : b ≤ s/2 := by
        have he : c*ω ≤ (1/2 : ℝ) := by
          have hω₂ : ω ≤ 1/2 := hω.2
          have h := mul_le_mul (show c ≤ 1 by simp [c]; linarith only [hk.1]) hω₂ hω.1.le zero_le_one
          simpa only [one_mul] using h
        calc
          b = s*(c*ω) := by unfold b; ring
          _ ≤ s*(1/2) := mul_le_mul_of_nonneg_left he hs.1.le
          _ = s/2 := by ring
      have hL : 0 < L := by dsimp [L]; linarith only [hb',hs.2]
      have hX₀ := (div_nonneg (mul_nonneg hL.le hD.le)
        (mul_nonneg hw₀.le (sub_nonneg.mpr hw₁.le))).trans (hE hL)
      exact hn.trans (mul_nonneg hγ₀.le hX₀)
    · have hX₀ : (1-f)*m₂ ≤ X := by
        rw [hX]
        have hk₁ : 0 ≤ (c-1)/b := div_nonneg (by simp [c]; linarith only [hk.1]) hb.le
        linarith only [hk₁,mul_nonneg hf.1.le hm₁]
      exact compare_nonpositive_difference hγ₀.le (sub_pos.mpr hf.2) hγcap hm₁
        (le_of_not_gt hdiff) hX₀

end Chord.Closing
