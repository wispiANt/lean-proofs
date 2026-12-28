module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Joined.WindowMerge.MeasuredCutoffMoment

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace WindowMerge

noncomputable section

open scoped Classical in
/-- Weighted layer cake for a measurable cutoff on an arbitrary
probability space. The primitive is specified by its increments. -/
theorem measured_cutoff_layer {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X)
    (b u : ℝ) (hbu : b ≤ u) (hclip : ∀ᵐ x ∂μ, X x ∈ Icc b u)
    (φ ψ : ℝ → ℝ) (hψ : IntervalIntegrable ψ volume b u)
    (hprim : ∀ z ∈ Icc b u, φ z = φ b+∫ s in b..z, ψ s) :
    (∫ x, φ (X x) ∂μ) = φ b+∫ s in b..u, ψ s*measuredCutoffTail μ X s := by
  let τ := volume.restrict (Ioc b u)
  let K (x : Ω) (s : ℝ) := if s ≤ X x then ψ s else 0
  have hS : MeasurableSet {q : Ω × ℝ | q.2 ≤ X q.1} :=
    measurableSet_le measurable_snd (hX.comp measurable_fst)
  have hψ' : Integrable ψ τ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hbu).1 hψ
  have hI : Integrable (fun q : Ω × ℝ => K q.1 q.2) (μ.prod τ) := by
    have h := ((measurePreserving_snd (μ := μ) (ν := τ)).integrable_comp_of_integrable hψ').indicator hS
    exact h
  have he : (fun x => φ (X x)) =ᵐ[μ] fun x => φ b+∫ s in b..u, K x s := by
    filter_upwards [hclip] with x hx
    have h := hprim (X x) hx
    rw [h]
    congr 1
    change (∫ s in b..X x, ψ s) = ∫ s in b..u, {z | z ≤ X x}.indicator ψ s
    rw [intervalIntegral.integral_indicator hx]
  have hK : Integrable (fun x => ∫ s in b..u, K x s) μ := by
    simp_rw [intervalIntegral.integral_of_le hbu]
    exact hI.integral_prod_left
  rw [integral_congr_ae he,integral_add (integrable_const (φ b)) hK,integral_const,
    measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  simp_rw [intervalIntegral.integral_of_le hbu]
  rw [integral_integral_swap hI]
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  let S := {x | z ≤ X x}
  have hS' : MeasurableSet S := measurableSet_le measurable_const hX
  change (∫ x, S.indicator (fun _ => ψ z) x ∂μ) = ψ z*μ.real S
  rw [integral_indicator hS',setIntegral_const,smul_eq_mul,mul_comm]

end
end WindowMerge
