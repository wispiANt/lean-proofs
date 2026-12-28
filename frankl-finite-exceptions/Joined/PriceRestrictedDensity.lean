module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Regular
public import Joined.PriceOverlap

@[expose] public section

/-! A compact part of the good-score event gives a Borel density
supported on sums actually attained by good samples. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

namespace Diffuse

set_option maxHeartbeats 1100000 in
theorem price_restricted_density {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Measure.InnerRegularCompactLTTop μ]
    (S : Ω → Vec n) (hS : Continuous S) (f : Vec n → ℝ)
    (hf : Measurable f) (hfI : Integrable f) (hf₀ : ∀ x, 0 ≤ f x)
    (hLaw : μ.map S = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (E : Set Ω) (hE : MeasurableSet E) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : Vec n → ℝ, Measurable g ∧ Integrable g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ f x) ∧
      (∀ x, 0 < g x → x ∈ S '' E) ∧ (∫ x, f x-g x) ≤ μ.real Eᶜ+ε := by
  obtain ⟨K,hKE,hK,hKε⟩ := hE.exists_isCompact_sdiff_lt (measure_ne_top μ E)
    (ENNReal.ofReal_ne_zero_iff.mpr hε)
  let V := S '' K
  have hV : MeasurableSet V := (hK.image hS).isClosed.measurableSet
  have hK₀ : MeasurableSet K := hK.isClosed.measurableSet
  let νK := (μ.restrict K).map S
  let ν := (volume : Measure (Vec n)).withDensity (fun x => ENNReal.ofReal (f x))
  have hν : νK ≤ ν := by
    rw [show ν = μ.map S from hLaw.symm]
    exact Measure.map_mono Measure.restrict_le_self hS.measurable
  haveI : IsFiniteMeasure ν := by rw [show ν = μ.map S from hLaw.symm]; infer_instance
  have hV₀ : νK Vᶜ = 0 := by
    rw [Measure.map_apply hS.measurable hV.compl,Measure.restrict_apply (hS.measurable hV.compl)]
    have he : S ⁻¹' Vᶜ ∩ K = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
      hx.1 (show S x ∈ V from ⟨x,hx.2,rfl⟩)
    rw [he,measure_empty]
  let k (x : Vec n) := min 1 (νK.rnDeriv ν x)
  have hk : Measurable k := measurable_const.min (Measure.measurable_rnDeriv _ _)
  have hk' : νK.rnDeriv ν =ᵐ[ν] k :=
    (Measure.rnDeriv_le_one_of_le hν).mono fun _ h => (min_eq_right h).symm
  let q (x : Vec n) := f x*(k x).toReal
  let g := V.indicator q
  have hq : Measurable q := hf.mul hk.ennreal_toReal
  have hqB (x : Vec n) : 0 ≤ q x ∧ q x ≤ f x := by
    have h₁ : (k x).toReal ≤ 1 := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top
        (show k x ≤ 1 from min_le_left _ _)
    exact ⟨mul_nonneg (hf₀ _) ENNReal.toReal_nonneg,mul_le_of_le_one_right (hf₀ _) h₁⟩
  have hg : Measurable g := hq.indicator hV
  have hgB (x : Vec n) : 0 ≤ g x ∧ g x ≤ f x := by
    by_cases hx : x ∈ V
    · rw [show g x = V.indicator q x from rfl,indicator_of_mem hx]
      exact hqB x
    · rw [show g x = V.indicator q x from rfl,indicator_of_notMem hx]
      exact ⟨le_rfl,hf₀ _⟩
  have hgI : Integrable g := hfI.mono' hg.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (hgB x).1]
    exact (hgB x).2)
  have hSmallq : νK = volume.withDensity (fun x => ENNReal.ofReal (q x)) := by
    rw [← Measure.withDensity_rnDeriv_eq νK ν (Measure.absolutelyContinuous_of_le hν),
      withDensity_congr_ae hk']
    change ((volume : Measure (Vec n)).withDensity (fun x => ENNReal.ofReal (f x))).withDensity k = _
    rw [← withDensity_mul _ hf.ennreal_ofReal hk]
    apply withDensity_congr_ae
    exact ae_of_all _ fun x => by
      change ENNReal.ofReal (f x)*k x = ENNReal.ofReal (f x*(k x).toReal)
      rw [ENNReal.ofReal_mul (hf₀ x),ENNReal.ofReal_toReal
        (((min_le_left _ _) : k x ≤ 1).trans_lt ENNReal.one_lt_top).ne]
  have hSmallg : νK = volume.withDensity (fun x => ENNReal.ofReal (g x)) := by
    calc
      _ = νK.restrict V := (Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hV₀)).symm
      _ = _ := by
        rw [hSmallq,restrict_withDensity hV,← withDensity_indicator hV]
        apply withDensity_congr_ae
        exact ae_of_all _ fun x => by
          change V.indicator (fun y => ENNReal.ofReal (q y)) x = ENNReal.ofReal (V.indicator q x)
          by_cases hx : x ∈ V
          · rw [indicator_of_mem hx,indicator_of_mem hx]
          · rw [indicator_of_notMem hx,indicator_of_notMem hx,ENNReal.ofReal_zero]
  have hMass (f : Vec n → ℝ) (hI : Integrable f) (h₀ : ∀ x, 0 ≤ f x) :
      (∫ x, f x) = (volume.withDensity (fun x => ENNReal.ofReal (f x))).real Set.univ := by
    rw [measureReal_def,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ h₀),
      ENNReal.toReal_ofReal (integral_nonneg h₀)]
  have hIntegrals : (∫ x, f x-g x) = μ.real Kᶜ := by
    rw [integral_sub hfI hgI,hMass f hfI hf₀,hMass g hgI (fun _ => (hgB _).1),
      ← hLaw,← hSmallg,map_measureReal_apply hS.measurable MeasurableSet.univ,preimage_univ,
      show νK.real Set.univ = μ.real K by
        simp [νK,map_measureReal_apply hS.measurable MeasurableSet.univ,measureReal_def,
          Measure.restrict_apply MeasurableSet.univ]]
    simp only [measureReal_def,measure_univ,ENNReal.toReal_one]
    simpa only [measureReal_def,measure_univ,ENNReal.toReal_one] using (measureReal_compl (μ := μ) hK₀).symm
  refine ⟨g,hg,hgI,hgB,?_ ,?_⟩
  · intro x hx
    have hx' : x ∈ V := by
      by_contra! hh
      rw [show g x = V.indicator q x from rfl,indicator_of_notMem hh] at hx
      exact (lt_irrefl _ hx)
    exact image_mono hKE hx'
  · rw [hIntegrals]
    have hSub : Kᶜ ⊆ Eᶜ ∪ (E \ K) := by
      intro x hx
      by_cases h : x ∈ E
      · exact Or.inr ⟨h,hx⟩
      · exact Or.inl h
    have hlt := ENNReal.toReal_mono ENNReal.ofReal_ne_top hKε.le
    rw [ENNReal.toReal_ofReal hε.le] at hlt
    exact ((measureReal_mono hSub).trans (measureReal_union_le _ _)).trans (add_le_add_right hlt _)

end Diffuse
