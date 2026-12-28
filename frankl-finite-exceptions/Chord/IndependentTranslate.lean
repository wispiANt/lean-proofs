module

public import Chord.IndependentTwoPointForm
public import Chord.IndependentQuota

@[expose] public section

/-! Shifting lower endpoints changes the quota and mean by the same
deterministic total, and preserves all accepted outcomes. -/

open MeasureTheory Set
open scoped MeasureTheory NNReal ENNReal

namespace Chord

noncomputable def UnitLaw.shiftDown {m l u : ℝ} (μ : UnitLaw m)
    (h : ∀ᵐ y ∂μ.measure, y ∈ Icc l u) (hu : u-l ≤ 1) : UnitLaw (m-l) := by
  let f (y : ℝ) := y-l
  have hf : Measurable f := by dsimp [f]; fun_prop
  refine ⟨μ.measure.map f, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance,
    (ae_map_iff hf.aemeasurable measurableSet_Icc).mpr
      (h.mono fun y hy => ⟨sub_nonneg.mpr hy.1,(sub_le_sub_right hy.2 _).trans hu⟩),?_⟩
  change (∫ y, id y ∂μ.measure.map f) = m-l
  rw [integral_map hf.aemeasurable aestronglyMeasurable_id]
  change (∫ y, y-l ∂μ.measure) = m-l
  rw [integral_sub μ.integrable_id (integrable_const _),μ.mean,integral_const]
  simp

theorem pi_lowerTail_shiftDown {d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (l : Fin d → ℝ) (b : ℝ) :
    (Measure.pi μ).real {y : Fin d → ℝ | ∑ i, y i ≤ b} =
      (Measure.pi fun i => (μ i).map (fun y : ℝ => y-l i)).real
        {y : Fin d → ℝ | ∑ i, y i ≤ b-∑ i, l i} := by
  let f (i : Fin d) (y : ℝ) := y-l i
  let F (y : Fin d → ℝ) (i : Fin d) := f i (y i)
  let A := {y : Fin d → ℝ | ∑ i, y i ≤ b-∑ i, l i}
  have hf (i : Fin d) : Measurable (f i) := by dsimp [f]; fun_prop
  have hF : Measurable F := Measurable.of_eval fun i => (hf i).comp (measurable_pi_apply i)
  have hA : MeasurableSet A := measurableSet_le (measurable_iidSum d) measurable_const
  have hpre : F ⁻¹' A = {y : Fin d → ℝ | ∑ i, y i ≤ b} := by
    ext y
    change (∑ i, (y i-l i)) ≤ b-∑ i, l i ↔ (∑ i, y i) ≤ b
    rw [Finset.sum_sub_distrib,sub_le_sub_iff_right]
  let (i : Fin d) : IsProbabilityMeasure ((μ i).map (f i)) :=
    (Measure.isProbabilityMeasure_map_iff (hf i).aemeasurable).mpr inferInstance
  have hmap : (Measure.pi μ).map F = Measure.pi (fun i => (μ i).map (f i)) :=
    Measure.pi_map_pi (fun i => (hf i).aemeasurable)
  change (Measure.pi μ).real _ = (Measure.pi (fun i => (μ i).map (f i))).real A
  rw [← hmap,map_measureReal_apply hF hA,hpre]

theorem independentLowerTail_shiftDown {d : ℕ} {m l u : Fin d → ℝ}
    (μ : ∀ i, UnitLaw (m i)) (h : ∀ i, ∀ᵐ y ∂(μ i).measure, y ∈ Icc (l i) (u i))
    (hu : ∀ i, u i-l i ≤ 1) (b : ℝ) :
    independentLowerTail μ b =
      independentLowerTail (fun i => (μ i).shiftDown (h i) (hu i)) (b-∑ i, l i) :=
  pi_lowerTail_shiftDown (fun i => (μ i).measure) l b

theorem shifted_twoPointLaw (l u : ℝ) (p : ℝ≥0) :
    (twoPointLaw l u p).map (fun y : ℝ => y-l) = twoPointLaw 0 (u-l) p := by
  have h : Measurable (fun y : ℝ => y-l) := by fun_prop
  rw [twoPointLaw,twoPointLaw,Measure.map_add _ _ h,Measure.map_smul,Measure.map_smul,
    Measure.map_dirac' h,Measure.map_dirac' h,sub_self]
  all_goals exact h.aemeasurable

theorem reindex_independentLowerTail {d : ℕ} {m : Fin d → ℝ} (μ : ∀ i, UnitLaw (m i))
    (e : Fin d ≃ Fin d) (b : ℝ) :
    independentLowerTail (fun i => μ (e i)) b = independentLowerTail μ b := by
  let F := MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) e
  let A := {y : Fin d → ℝ | ∑ i, y i ≤ b}
  let M (i : Fin d) := (μ i).measure
  have hF : MeasurePreserving F (Measure.pi fun i => M (e i)) (Measure.pi M) :=
    measurePreserving_piCongrLeft M e
  have hA : MeasurableSet A := measurableSet_le (measurable_iidSum d) measurable_const
  have hpre : F ⁻¹' A = A := by
    ext y
    change (∑ i, F y i) ≤ b ↔ (∑ i, y i) ≤ b
    have he := e.sum_comp (F y)
    have he' : (∑ i, F y (e i)) = ∑ i, y i := by
      apply Finset.sum_congr rfl
      intro i _
      exact MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => ℝ) y i
    rw [← he,he']
  change (Measure.pi (fun i => M (e i))).real A = (Measure.pi M).real A
  rw [← hF.map_eq,map_measureReal_apply hF.measurable hA,hpre]

end Chord
