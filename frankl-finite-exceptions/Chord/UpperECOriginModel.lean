module

public import Chord.UpperECOriginError
public import Chord.LowerEOriginModel

@[expose] public section

/-! Upper E and C on rectangles meeting a = 0. -/

open Set

namespace Chord.AnalyticKernel

noncomputable def upperEBound (m δ : ℝ) : ℝ := (δ-(2-m)/3)/2+2/25

noncomputable def originUpperEA₀ (pos : Bool) (m : ℝ) : ℝ :=
  if pos then 150/10000+(556/10000)*m else 342/10000-(683/10000)*m

noncomputable def originUpperEA₁ (pos : Bool) (m : ℝ) : ℝ :=
  if pos then 26/10000-(36/10000)*m else 35/10000+(1017/10000)*m

noncomputable def originCA₀ (pos : Bool) (m : ℝ) : ℝ :=
  if pos then 2664/10000+(1688/10000)*m else 1683/10000+(1171/10000)*m

noncomputable def originCA₁ (pos : Bool) (m : ℝ) : ℝ :=
  if pos then 115/10000+(168/10000)*m else 433/10000+(1499/10000)*m

noncomputable def upperEOriginNumerator (pos : Bool) (a m δ P K E q : ℝ) : ℝ :=
  let A₁ := originUpperEA₁ pos m
  upperENumerator a P K E q (lowerEOriginCap m) (lowerEOriginVariance m δ)
    (originUpperEA₀ pos m+a*A₁) A₁ (lowerEOriginMean pos δ) (if pos then 1 else -1) (upperEBound m δ)

noncomputable def cOriginNumerator (pos : Bool) (a m δ P K q : ℝ) : ℝ :=
  let A₁ := originCA₁ pos m
  let S := if pos then a*lowerEBound m δ else -a*upperEBound m δ
  cNumerator a P K q (lowerEOriginCap m) (lowerEOriginVariance m δ)
    (originCA₀ pos m+a*A₁) A₁ (lowerEOriginMean pos δ) S (8/5-(6/25)*m)

noncomputable def upperEOriginActual (pos : Bool) (a m δ : ℝ) : ℝ :=
  let t := lowerEOriginMean pos m
  upperEOriginNumerator pos a m δ (psi 1 a)
    (normalizedMoment 0 t a) (kernelEtaCore t a) (Real.exp (-(t*a)))

noncomputable def upperEOriginApprox (pos : Bool) (a m δ : ℝ) : ℝ :=
  let t := lowerEOriginMean pos m
  upperEOriginNumerator pos a m δ (normalizedPsiTaylor 4 a)
    (normalizedMomentTaylor 0 4 t a) (kernelEtaCoreTaylor 4 t a) (expTaylor 4 (-(t*a)))

noncomputable def cOriginActual (pos : Bool) (a m δ : ℝ) : ℝ :=
  let t := lowerEOriginMean pos m
  cOriginNumerator pos a m δ (psi 1 a)
    (normalizedMoment 0 t a) (Real.exp (-(t*a)))

noncomputable def cOriginApprox (pos : Bool) (a m δ : ℝ) : ℝ :=
  let t := lowerEOriginMean pos m
  cOriginNumerator pos a m δ (normalizedPsiTaylor 4 a)
    (normalizedMomentTaylor 0 4 t a) (expTaylor 4 (-(t*a)))

private theorem origin_common_bounds (pos : Bool) {m δ : ℝ}
    (hm : m ∈ Icc 0 (7/64)) (hδ : δ ∈ Icc ((2-m)/3) (28/25)) :
    lowerEOriginMean pos m ∈ Icc (0 : ℝ) 1 ∧
    |lowerEOriginCap m| ≤ 1 ∧ |lowerEOriginVariance m δ| ≤ 3 ∧
    |lowerEOriginMean pos δ| ≤ 2 ∧ |upperEBound m δ| ≤ 1 ∧ |lowerEBound m δ| ≤ 1 := by
  have hm₀ := hm.1
  have hm₁ := hm.2
  have hδ₀ : 0 ≤ δ := by linarith only [hδ.1, hm₁]
  have hδ₁ := hδ.2
  have hmr : (83/50 : ℝ)*m ∈ Icc 0 1 := ⟨by positivity,by linarith only [hm₁]⟩
  have hc : |lowerEOriginCap m| ≤ 1 := by
    unfold lowerEOriginCap
    rw [abs_of_nonneg (mul_nonneg hmr.1 (sub_nonneg.mpr hmr.2))]
    exact (mul_le_of_le_one_right hmr.1 (by linarith only [hmr.1])).trans hmr.2
  have hv : |lowerEOriginVariance m δ| ≤ 3 := by
    have hz : 0 ≤ 1-m := by linarith only [hm₁]
    have h₁ := mul_le_of_le_one_right (show 0 ≤ 1+δ by positivity)
      (show 1-m ≤ 1 by linarith only [hm₀])
    have h₂ := pow_le_pow_left₀ hm₀ hm₁ 2
    unfold lowerEOriginVariance
    rw [abs_of_nonneg (add_nonneg (mul_nonneg (by positivity) hz)
      (mul_nonneg (by norm_num) (sq_nonneg _)))]
    nlinarith only [h₁,h₂,hδ₁]
  refine ⟨?_,hc,hv,?_,?_,?_⟩
  · cases pos <;> simp only [lowerEOriginMean,Bool.false_eq_true,ite_false,ite_true] <;>
      constructor <;> linarith only [hm₀,hm₁]
  · cases pos <;> simp only [lowerEOriginMean,Bool.false_eq_true,ite_false,ite_true] <;>
      apply abs_le.mpr <;> constructor <;> linarith only [hδ₀,hδ₁]
  · unfold upperEBound
    exact abs_le.mpr ⟨by linarith only [hδ.1],by linarith only [hδ₁,hm₁]⟩
  · unfold lowerEBound
    exact abs_le.mpr ⟨by linarith only [hδ₀,hm₀],by linarith only [hδ₁,hm₁]⟩

theorem upperEOriginApprox_error (pos : Bool) {a m δ : ℝ} (ha : a ∈ Ioc 0 (1/16))
    (hm : m ∈ Icc 0 (7/64)) (hδ : δ ∈ Icc ((2-m)/3) (28/25)) :
    |upperEOriginActual pos a m δ-upperEOriginApprox pos a m δ| ≤ 1/10000 := by
  obtain ⟨ht,hν,hV,hd,hU,_⟩ := origin_common_bounds pos hm hδ
  have hm₀ := hm.1
  have hm₁ := hm.2
  have ha₀ := ha.1.le
  have ha₁ := ha.2
  have ham := mul_le_mul_of_nonneg_left hm₁ ha₀
  have ham₀ := mul_nonneg ha₀ hm₀
  unfold upperEOriginActual upperEOriginApprox upperEOriginNumerator
  apply upperENumerator_origin_error ha ht hν hV _ _ hd _ hU
  · cases pos <;> simp only [originUpperEA₀,originUpperEA₁,Bool.false_eq_true,ite_false,ite_true] <;>
      apply abs_le.mpr <;> constructor <;> nlinarith only [hm₀,hm₁,ha₀,ha₁,ham,ham₀]
  · cases pos <;> simp only [originUpperEA₁,Bool.false_eq_true,ite_false,ite_true] <;>
      apply abs_le.mpr <;> constructor <;> linarith only [hm₀,hm₁]
  · cases pos <;> norm_num

theorem cOriginApprox_error (pos : Bool) {a m δ : ℝ} (ha : a ∈ Ioc 0 (1/16))
    (hm : m ∈ Icc 0 (7/64)) (hδ : δ ∈ Icc ((2-m)/3) (28/25)) :
    |cOriginActual pos a m δ-cOriginApprox pos a m δ| ≤ 1/10000 := by
  obtain ⟨ht,hν,hV,hd,hU,hL⟩ := origin_common_bounds pos hm hδ
  have hm₀ := hm.1
  have hm₁ := hm.2
  have ha₀ := ha.1.le
  have ha₁ := ha.2
  have ham := mul_le_mul_of_nonneg_left hm₁ ha₀
  have ham₀ := mul_nonneg ha₀ hm₀
  have hκ : |(8/5 : ℝ)-(6/25)*m| ≤ 2 :=
    abs_le.mpr ⟨by linarith only [hm₁],by linarith only [hm₀]⟩
  have hS : |if pos then a*lowerEBound m δ else -a*upperEBound m δ| ≤ 1 := by
    have hae : a ≤ 1 := ha₁.trans (by norm_num)
    cases pos
    · simpa only [Bool.false_eq_true,ite_false,abs_mul,abs_neg,abs_of_nonneg ha₀] using
        (mul_le_of_le_one_right ha₀ hU).trans hae
    · simpa only [ite_true,abs_mul,abs_of_nonneg ha₀] using
        (mul_le_of_le_one_right ha₀ hL).trans hae
  unfold cOriginActual cOriginApprox cOriginNumerator
  apply cNumerator_origin_error ha ht hν hV _ _ hd _
  · cases pos <;> simp only [originCA₀,originCA₁,Bool.false_eq_true,ite_false,ite_true] <;>
      apply abs_le.mpr <;> constructor <;> nlinarith only [hm₀,hm₁,ha₀,ha₁,ham,ham₀]
  · cases pos <;> simp only [originCA₁,Bool.false_eq_true,ite_false,ite_true] <;>
      apply abs_le.mpr <;> constructor <;> linarith only [hm₀,hm₁]
  · exact (abs_sub _ _).trans (by linarith only [hS,hκ])

end Chord.AnalyticKernel
