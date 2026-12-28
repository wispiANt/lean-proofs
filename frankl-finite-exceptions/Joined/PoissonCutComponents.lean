module

public import Joined.PoissonLawAlgebra

@[expose] public section

/-! Closed-cut first moments under independent addition. -/

open Set MeasureTheory

noncomputable section

namespace Diffuse

def poissonCutMoment (P : ProbabilityMeasure ℝ) (b : ℝ) : ℝ :=
  ∫ x in Iic b, x ∂(P : Measure ℝ)


def cutCoordinate {X : Type*} (f g : X → ℝ) (b : ℝ) : X → ℝ :=
  (f ⁻¹' Iic b).indicator g

private theorem measurable_cutCoordinate {X : Type*} [MeasurableSpace X]
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) (b : ℝ) :
    Measurable (cutCoordinate f g b) :=
  hg.indicator (hf measurableSet_Iic)

private theorem integrable_cutCoordinate {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} (hf : Measurable f) (hg : Integrable g μ) (b : ℝ) :
    Integrable (cutCoordinate f g b) μ :=
  hg.indicator (hf measurableSet_Iic)

def poissonCutFirst (P Q : ProbabilityMeasure ℝ) (b : ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, cutCoordinate (fun p => p.1+p.2) Prod.fst b z
    ∂(P : Measure ℝ).prod (Q : Measure ℝ)

theorem poissonCutFirst_eq (P Q : ProbabilityMeasure ℝ) (b : ℝ) :
    poissonCutFirst P Q b = ∫ z : ℝ × ℝ, (if z.1+z.2 ≤ b then z.1 else 0)
      ∂(P : Measure ℝ).prod (Q : Measure ℝ) := rfl

theorem poisson_cut_moment_three (P Q R : ProbabilityMeasure ℝ) (b : ℝ)
    (hP : Integrable id (P : Measure ℝ)) (hQ : Integrable id (Q : Measure ℝ))
    (hR : Integrable id (R : Measure ℝ)) :
    poissonCutMoment (poissonLawSum P (poissonLawSum Q R)) b =
      poissonCutFirst P (poissonLawSum Q R) b +
      poissonCutFirst Q (poissonLawSum P R) b +
      poissonCutFirst R (poissonLawSum P Q) b := by
  let p := (P : Measure ℝ)
  let q := (Q : Measure ℝ)
  let r := (R : Measure ℝ)
  let J := p.prod (q.prod r)
  let A (z : ℝ × ℝ × ℝ) := (z.1,z.2.1+z.2.2)
  let B (z : ℝ × ℝ × ℝ) := (z.2.1,z.1+z.2.2)
  let C (z : ℝ × ℝ × ℝ) := (z.2.2,z.1+z.2.1)
  let s (z : ℝ × ℝ × ℝ) := z.1+(z.2.1+z.2.2)
  have hA : J.map A = p.prod (poissonLawSum Q R : Measure ℝ) := by
    change J.map (Prod.map id (fun z : ℝ × ℝ => z.1+z.2)) = _
    rw [← Measure.map_prod_map p (q.prod r) measurable_id (by fun_prop), Measure.map_id]
    rfl
  have hSwap (a b c : Measure ℝ) [SFinite a] [SFinite b] [SFinite c] :
      (a.prod (b.prod c)).map (fun z : ℝ × ℝ × ℝ => (z.2.1,z.1,z.2.2)) =
        b.prod (a.prod c) := by
    have hf := (measurePreserving_prodAssoc a b c).symm
    have hg := (Measure.measurePreserving_swap (μ := a) (ν := b)).prod (MeasurePreserving.id c)
    have h := (measurePreserving_prodAssoc b a c).comp (hg.comp hf)
    exact h.map_eq
  have hB : J.map B = q.prod (poissonLawSum P R : Measure ℝ) := by
    rw [show B = Prod.map id (fun z : ℝ × ℝ => z.1+z.2) ∘
      (fun z : ℝ × ℝ × ℝ => (z.2.1,z.1,z.2.2)) from rfl, ← Measure.map_map (by fun_prop) (by fun_prop),
      show J = p.prod (q.prod r) from rfl,hSwap]
    rw [← Measure.map_prod_map q (p.prod r) measurable_id (by fun_prop), Measure.map_id]
    rfl
  have hC : J.map C = r.prod (poissonLawSum P Q : Measure ℝ) := by
    let f := (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)).symm
    let g := MeasurableEquiv.prodComm (α := ℝ × ℝ) (β := ℝ)
    have hf := (measurePreserving_prodAssoc p q r).symm
    have hg := Measure.measurePreserving_swap (μ := p.prod q) (ν := r)
    have h := (hg.comp hf).map_eq
    rw [show C = Prod.map id (fun z : ℝ × ℝ => z.1+z.2) ∘ (g ∘ f) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop)]
    change (J.map (g ∘ f)).map _ = _
    rw [show J.map (g ∘ f) = r.prod (p.prod q) from h]
    rw [← Measure.map_prod_map r (p.prod q) measurable_id (by fun_prop), Measure.map_id]
    rfl
  have hs : J.map s = (poissonLawSum P (poissonLawSum Q R) : Measure ℝ) := by
    change J.map ((fun z : ℝ × ℝ => z.1+z.2) ∘ A) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop),hA]
    rfl
  have hsM : Measurable s := by fun_prop
  have h₁ : Integrable (cutCoordinate s (fun z => z.1) b) J :=
    integrable_cutCoordinate hsM (hP.comp_fst (q.prod r)) b
  have h₂ : Integrable (cutCoordinate s (fun z => z.2.1) b) J :=
    integrable_cutCoordinate hsM ((hQ.comp_fst r).comp_snd p) b
  have h₃ : Integrable (cutCoordinate s (fun z => z.2.2) b) J :=
    integrable_cutCoordinate hsM ((hR.comp_snd q).comp_snd p) b
  have he (X Y : ProbabilityMeasure ℝ) (F : ℝ × ℝ × ℝ → ℝ × ℝ)
      (hF : Measurable F) (h : J.map F = (X : Measure ℝ).prod (Y : Measure ℝ)) :
      poissonCutFirst X Y b = ∫ z, cutCoordinate (fun t : ℝ × ℝ => t.1+t.2) Prod.fst b (F z) ∂J := by
    unfold poissonCutFirst
    rw [← h, integral_map hF.aemeasurable
      (measurable_cutCoordinate (by fun_prop) measurable_fst b).aestronglyMeasurable]
  unfold poissonCutMoment
  rw [← hs, ← integral_indicator measurableSet_Iic]
  have hmap := integral_map (μ := J) (f := (Iic b).indicator id)
    hsM.aemeasurable (measurable_id.indicator measurableSet_Iic).aestronglyMeasurable
  change (∫ x, (Iic b).indicator id x ∂J.map s) = _
  rw [hmap,he P _ A (by fun_prop) hA, he Q _ B (by fun_prop) hB, he R _ C (by fun_prop) hC]
  have e₁ : cutCoordinate (fun t : ℝ × ℝ => t.1+t.2) Prod.fst b ∘ A =
      cutCoordinate s (fun z => z.1) b := rfl
  have e₂ : cutCoordinate (fun t : ℝ × ℝ => t.1+t.2) Prod.fst b ∘ B =
      cutCoordinate s (fun z => z.2.1) b := by
    funext z
    have hz : (B z).1+(B z).2 = s z := by unfold B s; ring
    dsimp only [Function.comp_apply,cutCoordinate]
    by_cases h : s z ≤ b
    · have h' : B z ∈ (fun t : ℝ × ℝ => t.1+t.2) ⁻¹' Iic b := by
        change (B z).1+(B z).2 ≤ b
        simpa only [hz] using h
      rw [indicator_of_mem h',indicator_of_mem (show z ∈ s ⁻¹' Iic b from h)]
    · have h' : B z ∉ (fun t : ℝ × ℝ => t.1+t.2) ⁻¹' Iic b := by
        change ¬ (B z).1+(B z).2 ≤ b
        simpa only [hz] using h
      rw [indicator_of_notMem h',indicator_of_notMem (show z ∉ s ⁻¹' Iic b from h)]
  have e₃ : cutCoordinate (fun t : ℝ × ℝ => t.1+t.2) Prod.fst b ∘ C =
      cutCoordinate s (fun z => z.2.2) b := by
    funext z
    have hz : (C z).1+(C z).2 = s z := by unfold C s; ring
    dsimp only [Function.comp_apply,cutCoordinate]
    by_cases h : s z ≤ b
    · have h' : C z ∈ (fun t : ℝ × ℝ => t.1+t.2) ⁻¹' Iic b := by
        change (C z).1+(C z).2 ≤ b
        simpa only [hz] using h
      rw [indicator_of_mem h',indicator_of_mem (show z ∈ s ⁻¹' Iic b from h)]
    · have h' : C z ∉ (fun t : ℝ × ℝ => t.1+t.2) ⁻¹' Iic b := by
        change ¬ (C z).1+(C z).2 ≤ b
        simpa only [hz] using h
      rw [indicator_of_notMem h',indicator_of_notMem (show z ∉ s ⁻¹' Iic b from h)]
  rw [show (fun z => cutCoordinate (fun t : ℝ × ℝ => t.1+t.2) Prod.fst b (A z)) =
      cutCoordinate s (fun z => z.1) b from e₁,
    show (fun z => cutCoordinate (fun t : ℝ × ℝ => t.1+t.2) Prod.fst b (B z)) =
      cutCoordinate s (fun z => z.2.1) b from e₂,
    show (fun z => cutCoordinate (fun t : ℝ × ℝ => t.1+t.2) Prod.fst b (C z)) =
      cutCoordinate s (fun z => z.2.2) b from e₃, ← integral_add' h₁ h₂,
    ← integral_add (h₁.add h₂) h₃]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    simp only [cutCoordinate,Pi.add_apply]
    by_cases h : s z ≤ b
    · rw [indicator_of_mem (show s z ∈ Iic b from h)]
      simp only [indicator_of_mem (show z ∈ s ⁻¹' Iic b from h),id_eq]
      unfold s
      ring
    · rw [indicator_of_notMem (show s z ∉ Iic b from h)]
      simp only [indicator_of_notMem (show z ∉ s ⁻¹' Iic b from h),add_zero]

end Diffuse
