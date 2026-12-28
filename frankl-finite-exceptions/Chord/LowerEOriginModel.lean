module

public import Chord.LowerEOriginError

@[expose] public section

open Set

namespace Chord.AnalyticKernel

def lowerEOriginMean {R : Type*} [One R] [Sub R] (pos : Bool) (m : R) : R :=
  if pos then 1-m else m

def lowerEOriginA₀ {R : Type*} [Field R] (pos : Bool) (m : R) : R :=
  if pos then 302/10000-(603/10000)*m else 389/10000+(129/10000)*m

def lowerEOriginA₁ {R : Type*} [Field R] (pos : Bool) (m : R) : R :=
  if pos then 88/10000+(494/10000)*m else 2/10000+(34/10000)*m

noncomputable def lowerEOriginCap (m : ℝ) : ℝ :=
  (83/50)*m*(1-(83/50)*m)

noncomputable def lowerEOriginVariance (m δ : ℝ) : ℝ :=
  (1+δ)*(1-m)+(109/100)*m^2

noncomputable def lowerEBound (m δ : ℝ) : ℝ :=
  -(38/100)+(472/1000)*δ+(155/1000)*m

noncomputable def lowerEOriginNumerator (pos : Bool) (a m δ P K E q : ℝ) : ℝ :=
  let A := lowerEOriginA₀ pos m + a*lowerEOriginA₁ pos m
  lowerENumerator a P K E q (lowerEOriginCap m) (lowerEOriginVariance m δ) A
    (lowerEOriginA₁ pos m) (lowerEOriginMean pos δ) (if pos then 1 else -1) (lowerEBound m δ)

noncomputable def lowerEOriginActual (pos : Bool) (a m δ : ℝ) : ℝ :=
  let t := lowerEOriginMean pos m
  lowerEOriginNumerator pos a m δ (psi 1 a)
    (normalizedMoment 0 t a) (kernelEtaCore t a) (Real.exp (-(t*a)))

noncomputable def lowerEOriginApprox (pos : Bool) (a m δ : ℝ) : ℝ :=
  let t := lowerEOriginMean pos m
  lowerEOriginNumerator pos a m δ (normalizedPsiTaylor 4 a)
    (normalizedMomentTaylor 0 4 t a) (kernelEtaCoreTaylor 4 t a) (expTaylor 4 (-(t*a)))

theorem lowerEOriginApprox_error (pos : Bool) {a m δ : ℝ} (ha : a ∈ Ioc 0 (1/16))
    (hm : m ∈ Icc 0 (7/64)) (hδ : δ ∈ Icc ((2-m)/3) (28/25)) :
    |lowerEOriginActual pos a m δ-lowerEOriginApprox pos a m δ| ≤ 1/10000 := by
  have hm₀ := hm.1
  have hm₁ := hm.2
  have ha₀ := ha.1.le
  have ha₁ := ha.2
  have hδ₁ := hδ.2
  have hδ₀ : 0 ≤ δ := by linarith only [hδ.1,hm₁]
  have hv : (83/50 : ℝ)*m ∈ Icc 0 1 := ⟨by positivity,by linarith only [hm₁]⟩
  have hν : |lowerEOriginCap m| ≤ 1 := by
    unfold lowerEOriginCap
    rw [abs_of_nonneg (mul_nonneg hv.1 (sub_nonneg.mpr hv.2))]
    exact (mul_le_of_le_one_right hv.1 (by linarith only [hv.1])).trans hv.2
  have hV : |lowerEOriginVariance m δ| ≤ 3 := by
    have hz : 0 ≤ 1-m := by linarith only [hm₁]
    have h₁ := mul_le_of_le_one_right (show 0 ≤ 1+δ by positivity)
      (show 1-m ≤ 1 by linarith only [hm₀])
    have h₂ := pow_le_pow_left₀ hm₀ hm₁ 2
    unfold lowerEOriginVariance
    rw [abs_of_nonneg (add_nonneg (mul_nonneg (by positivity) hz)
      (mul_nonneg (by norm_num) (sq_nonneg _)))]
    nlinarith only [h₁,h₂,hδ₁]
  have hL : |lowerEBound m δ| ≤ 1 := by
    unfold lowerEBound
    apply abs_le.mpr
    constructor <;> linarith only [hm₀,hm₁,hδ₀,hδ₁]
  unfold lowerEOriginActual lowerEOriginApprox lowerEOriginNumerator
  apply lowerENumerator_origin_error ha _ hν hV _ _ _ _ hL
  · cases pos <;> simp only [lowerEOriginMean, Bool.false_eq_true, ite_false, ite_true] <;>
      constructor <;> linarith only [hm₀,hm₁]
  · have haP := mul_le_mul_of_nonneg_left hm₁ ha₀
    have haM := mul_nonneg ha₀ hm₀
    cases pos <;> simp only [lowerEOriginA₀,lowerEOriginA₁,Bool.false_eq_true,ite_false,ite_true] <;>
      apply abs_le.mpr <;> constructor <;> nlinarith only [hm₀,hm₁,ha₀,ha₁,haP,haM]
  · cases pos <;> simp only [lowerEOriginA₁,Bool.false_eq_true,ite_false,ite_true] <;>
      apply abs_le.mpr <;> constructor <;> linarith only [hm₀,hm₁]
  · cases pos <;> simp only [lowerEOriginMean,Bool.false_eq_true,ite_false,ite_true] <;>
      apply abs_le.mpr <;> constructor <;> linarith only [hδ₀,hδ₁]
  · cases pos <;> norm_num

theorem lowerEOriginActual_nonneg_of_endpoints (pos : Bool) {a m δ : ℝ}
    (hm : m ∈ Icc 0 (7/64)) (hδ : δ ∈ Icc ((2-m)/3) (28/25))
    (hlo : 0 ≤ lowerEOriginActual pos a m ((2-m)/3))
    (hhi : 0 ≤ lowerEOriginActual pos a m (28/25)) :
    0 ≤ lowerEOriginActual pos a m δ := by
  let l := (2-m)/3
  let h : ℝ := 28/25
  have hgap : 0 < h-l := by dsimp [h,l]; linarith only [hm.1]
  have he : lowerEOriginActual pos a m δ =
      ((h-δ)*lowerEOriginActual pos a m l+(δ-l)*lowerEOriginActual pos a m h)/(h-l) := by
    apply (eq_div_iff hgap.ne').mpr
    cases pos <;> simp only [lowerEOriginActual,lowerEOriginNumerator,lowerEOriginVariance,
      lowerENumerator,lowerEBound,lowerEOriginMean,Bool.false_eq_true,ite_false,ite_true] <;> ring
  rw [he]
  exact div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hδ.2) hlo)
    (mul_nonneg (sub_nonneg.mpr hδ.1) hhi)) hgap.le

end Chord.AnalyticKernel
