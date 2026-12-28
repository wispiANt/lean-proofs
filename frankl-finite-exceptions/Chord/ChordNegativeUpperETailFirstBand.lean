module

public import Chord.ChordNegativeLowerETailFirstBand
public import Chord.UpperECOriginModel

@[expose] public section

/-! An analytic estimate for the negative upper-E tail in the first
mean band. It uses the same ratio and weight bounds as lower E. -/

open Set

namespace Chord.AnalyticKernel

private theorem negative_upperE_tail_scalar {a x m δ r y w : ℝ}
    (ha : 0 ≤ a) (hx : x ∈ Icc 0 (1/16)) (hax : a*x=1)
    (hm : m ∈ Icc 0 (7/64)) (hδ : δ ∈ Icc ((2-m)/3) (28/25))
    (hδ' : δ ∈ Icc (3/5) (28/25)) (hr : 27/4 ≤ r) (hy : 1 ≤ y)
    (hw : (7/20)*(1+δ)*r ≤ w) :
    let A₀ := originUpperEA₀ false m
    let A₁ := originUpperEA₁ false m
    let j := r*(y-δ)
    0 ≤ upperEBound m δ-x*(1/2-j)+(A₀+a*A₁)*(w-(1-j+r*x))-A₁*r := by
  intro A₀ A₁ j
  let C := (7/20)*(1+δ)+1-δ
  have hA₀ : A₀ ∈ Icc (26/1000) (342/10000) := by
    change 26/1000 ≤ (342/10000 : ℝ)-(683/10000)*m ∧
      (342/10000 : ℝ)-(683/10000)*m ≤ 342/10000
    constructor <;> linarith only [hm.1,hm.2]
  have hA₁ : 0 ≤ A₁ := by
    change 0 ≤ (35/10000 : ℝ)+(1017/10000)*m
    linarith only [hm.1]
  have hr₀ : 0 ≤ r := by linarith only [hr]
  have hC : (3/5 : ℝ) ≤ C := by unfold C; linarith only [hδ'.2]
  have hC' : (1/3 : ℝ) ≤ C-2*x := by linarith only [hC,hx.2]
  have hpart : 0 ≤ r*(C-2*x)-1 := by
    have hp := mul_le_mul hr hC' (by norm_num) hr₀
    linarith only [hp]
  have hb : r*(C-x)-1 ≤ w-(1-j+r*x) := by
    have hp := mul_nonneg hr₀ (sub_nonneg.mpr hy)
    dsimp [C,j]
    nlinarith only [hp,hw]
  have hterm : -(3/25)*r*x ≤ r*x*(y-δ) := by
    have hb : (-3/25 : ℝ) ≤ y-δ := by linarith only [hy,hδ.2]
    linarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg hr₀ hx.1)]
  have htarget : (2/25 : ℝ) ≤ upperEBound m δ := by
    unfold upperEBound
    linarith only [hδ.1]
  have hbig : (1/2 : ℝ) ≤ C-x := by linarith only [hC,hx.2]
  have hbig' : 0 ≤ C-x := (by norm_num : (0 : ℝ) ≤ 1/2).trans hbig
  have hx' : (3/25)*x ≤ (13/1000 : ℝ) := by linarith only [hx.2]
  have hprod : (3/25)*r*x ≤ A₀*(r*(C-x)) := by
    have h := mul_le_mul hA₀.1 hbig (by norm_num) (by linarith only [hA₀.1])
    have hb' : (3/25)*x ≤ A₀*(C-x) := hx'.trans (by linarith only [h])
    have h' := mul_le_mul_of_nonneg_left hb' hr₀
    nlinarith only [h']
  have he : a*A₁*(r*(C-x)-1)-A₁*r = a*A₁*(r*(C-2*x)-1) := by
    linear_combination (A₁*r)*hax
  have hA : 0 ≤ A₀+a*A₁ := add_nonneg (by linarith only [hA₀.1]) (mul_nonneg ha hA₁)
  have hpb := mul_le_mul_of_nonneg_left hb hA
  have hp := mul_nonneg (mul_nonneg ha hA₁) hpart
  dsimp [j]
  nlinarith only [he,hpb,hp,hprod,hterm,htarget,hA₀.2,hx.2]

theorem negativeUpperE_tailFirstMeanBand_pointwise {d : ℕ} {a m δ V : ℝ}
    (ha : 16 ≤ a) (hm : m ∈ Icc (0 : ℝ) (7/64))
    (hδ : δ ∈ Icc ((2-m)/3) (28/25))
    (hV : lowerEOriginVariance m δ ≤ V) (hν : V/(d : ℝ) ≤ lowerEOriginCap m) :
    let s := -a
    let R := kernelRatio m s
    let j := curveJ m δ s
    let A₁ := originUpperEA₁ false m
    let A := originUpperEA₀ false m+a*A₁
    0 ≤ upperEBound m δ-(j-1/2)/s+A*(curveW d m V s-(1-j+R/s))-A₁* |R| := by
  intro s R j A₁ A
  obtain ⟨hdiv,hj,heta,hx,hax,hy,hδ',hB,hw⟩ := negativeTailFirstMeanBand_estimates ha hm hδ hV hν
  change R/s = |R| *(1/a) at hdiv
  change j = |R| *(1/(1-Real.exp (-a))-δ) at hj
  change (j-1/2)/s = (1/a)*(1/2-j) at heta
  rw [heta,hj,hdiv]
  have hδ₀ : 0 ≤ 1+δ := by linarith only [hδ'.1]
  have hr : 27/4 ≤ |R| := by
    rcases hB with ⟨_,h⟩ | ⟨_,h⟩
    · exact (by norm_num : (27/4 : ℝ) ≤ 9).trans h
    · exact h
  have hW : (7/20)*(1+δ)* |R| ≤ curveW d m V s := by
    change (57/100)*(1+δ)*|R| ≤ curveW d m V s at hw
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) hδ₀) (abs_nonneg R)).trans hw
  exact negative_upperE_tail_scalar (by linarith only [ha]) hx hax hm hδ hδ' hr hy.1 hW

end Chord.AnalyticKernel
