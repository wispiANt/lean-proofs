module

public import Chord.ChordNegativeLowerETailFirstBand
public import Chord.ChordNegativeCTailPolynomial

@[expose] public section

/-! The negative C estimate for arguments of magnitude at least 16
throughout the first mean band. -/

open Set

namespace Chord.AnalyticKernel

private theorem negativeCTail_scalar {a m δ x y r w : ℝ} (ha : 0 < a)
    (hax : a*x = 1) (hx : x ∈ Icc 0 (1/16)) (hy : y ∈ Icc 1 (101/100))
    (hm : m ∈ Icc 0 (7/64)) (hδ : δ ∈ Icc ((2-m)/3) (28/25))
    (hr : 0 ≤ r) (hw : (57/100)*(1+δ)*r ≤ w)
    (hB : (m ≤ 1/16 ∧ 9 ≤ r) ∨ (1/16 ≤ m ∧ 27/4 ≤ r)) :
    let A₁ := originCA₁ false m
    let A := originCA₀ false m+a*A₁
    let B := 1-r*(y-δ)+r*x
    0 ≤ (2-A)*B+A*w-A₁*r-a*upperEBound m δ-(8/5-(6/25)*m) := by
  intro A₁ A B
  let A₀ := originCA₀ false m
  let G := A₀*x+A₁
  let c := negativeCTailRatioCoeff m δ x
  let p := negativeCTailConstant m δ x
  have hm₀ := hm.1
  have hx₀ := hx.1
  have hA₀ : 0 ≤ A₀ := by unfold A₀ originCA₀; norm_num; positivity
  have hA₁ : 0 ≤ A₁ := by unfold A₁ originCA₁; norm_num; positivity
  have hG : 0 ≤ G := add_nonneg (mul_nonneg hA₀ hx.1) hA₁
  have hEh : (2/25 : ℝ) ≤ upperEBound m δ := by unfold upperEBound; linarith only [hδ.1]
  have hκ : 2/5+(6/25)*m ≤ (1/2 : ℝ) := by linarith only [hm.2]
  have hp : p ≤ 0 := by
    change x*(2/5+(6/25)*m)-G-upperEBound m δ ≤ 0
    have h := mul_le_mul hx.2 hκ (by positivity) (by norm_num : (0 : ℝ) ≤ 1/16)
    linarith only [h,hG,hEh]
  have hpoly {r₀ : ℝ} (hr₀ : 0 < r₀) (hrB : r₀ ≤ r) (h : 0 ≤ r₀*c+p) : 0 ≤ r*c+p := by
    have hC : 0 ≤ c := nonneg_of_mul_nonneg_right (by linarith only [h,hp]) hr₀
    exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_right hrB hC) p)
  have hRC : 0 ≤ r*c+p := by
    rcases hB with ⟨hM,hrB⟩ | ⟨hM,hrB⟩
    · exact hpoly (by norm_num) hrB (negativeCTailPolynomial_nonneg false ⟨hm.1,hM⟩ hδ hx)
    · exact hpoly (by norm_num) hrB (negativeCTailPolynomial_nonneg true ⟨hM,hm.2⟩ hδ hx)
  have hW : G*((57/100)*(1+δ)*r+r*(1-δ)-1-r*x) ≤ G*(w-B) := by
    apply mul_le_mul_of_nonneg_left _ hG
    have h := mul_le_mul_of_nonneg_left hy.1 hr
    dsimp [B]
    linarith only [h,hw]
  have hBB : 2*x*(1-r*(101/100-δ)+r*x) ≤ 2*x*B := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := mul_le_mul_of_nonneg_left hy.2 hr
    dsimp [B]
    linarith only [h]
  have hIdentity : x*A = G := by
    unfold A G A₀
    linear_combination A₁*hax
  have hS : 0 ≤ x*((2-A)*B+A*w-A₁*r-a*upperEBound m δ-(8/5-(6/25)*m)) := by
    calc
      0 ≤ r*c+p := hRC
      _ ≤ 2*x*B+G*(w-B)-x*A₁*r-upperEBound m δ-(8/5-(6/25)*m)*x := by
        dsimp [c,p,negativeCTailConstant,negativeCTailRatioCoeff,G,A₀,A₁] at hW hBB ⊢
        linarith only [hW,hBB]
      _ = _ := by linear_combination (B-w)*hIdentity+upperEBound m δ*hax
  exact nonneg_of_mul_nonneg_right hS (by
    apply (mul_pos_iff_of_pos_left ha).mp
    rw [hax]
    exact zero_lt_one)

theorem negativeC_tailFirstMeanBand_pointwise {d : ℕ} {a m δ V : ℝ}
    (ha : 16 ≤ a) (hm : m ∈ Icc (0 : ℝ) (7/64))
    (hδ : δ ∈ Icc ((2-m)/3) (28/25))
    (hV : lowerEOriginVariance m δ ≤ V) (hcap : V/(d : ℝ) ≤ lowerEOriginCap m) :
    let s := -a
    let R := kernelRatio m s
    let j := curveJ m δ s
    let A₁ := originCA₁ false m
    let A := originCA₀ false m+a*A₁
    0 ≤ (2-A)*(1-j+R/s)+A*curveW d m V s-A₁*|R|-a*upperEBound m δ-(8/5-(6/25)*m) := by
  intro s R j A₁ A
  obtain ⟨hdiv,hj,_,hx,hax,hy,_,hB,hw⟩ := negativeTailFirstMeanBand_estimates ha hm hδ hV hcap
  change R/s = |R| *(1/a) at hdiv
  change j = |R| *(1/(1-Real.exp (-a))-δ) at hj
  rw [hdiv,hj]
  exact negativeCTail_scalar (by linarith only [ha]) hax hx hy hm hδ (abs_nonneg R) hw hB

end Chord.AnalyticKernel
