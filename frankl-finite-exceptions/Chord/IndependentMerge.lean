module

public import Chord.IndependentRemoveConstant
public import Mathlib.MeasureTheory.Group.Convolution

@[expose] public section

/-! The convolution of two coordinates preserves their total mean and
can replace them in the independent product law. -/

open MeasureTheory Set
open scoped MeasureTheory

namespace Chord

noncomputable def UnitLaw.merge {m m' : ℝ} (μ : UnitLaw m) (ν : UnitLaw m')
    (hsum : ∀ᵐ y ∂μ.measure.prod ν.measure, y.1+y.2 ≤ 1) : UnitLaw (m+m') := by
  let P := μ.measure.prod ν.measure
  let S (y : ℝ × ℝ) := y.1+y.2
  have hS : Measurable S := by dsimp [S]; fun_prop
  have hP : IsProbabilityMeasure (μ.measure ∗ ν.measure) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  have hs : ∀ᵐ y ∂P, S y ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae μ.support,
      Measure.quasiMeasurePreserving_snd.ae ν.support,hsum] with y hy hz h
    exact ⟨add_nonneg hy.1 hz.1,h⟩
  refine ⟨μ.measure ∗ ν.measure,hP,
    (ae_map_iff hS.aemeasurable measurableSet_Icc).mpr hs,?_⟩
  change (∫ x, id x ∂P.map S) = m+m'
  rw [integral_map hS.aemeasurable aestronglyMeasurable_id]
  change (∫ y, y.1+y.2 ∂P) = m+m'
  have hF : MeasurePreserving Prod.fst P μ.measure := measurePreserving_fst
  have hG : MeasurePreserving Prod.snd P ν.measure := measurePreserving_snd
  have hf : Integrable (fun y : ℝ × ℝ => y.1) P :=
    hF.integrable_comp_of_integrable μ.integrable_id
  have hg : Integrable (fun y : ℝ × ℝ => y.2) P :=
    hG.integrable_comp_of_integrable ν.integrable_id
  rw [integral_add hf hg]
  change (∫ y, id (Prod.fst y) ∂P)+(∫ y, id (Prod.snd y) ∂P) = _
  rw [← integral_map hF.measurable.aemeasurable aestronglyMeasurable_id,
    ← integral_map hG.measurable.aemeasurable aestronglyMeasurable_id,hF.map_eq,hG.map_eq]
  exact congrArg₂ (· + ·) μ.mean ν.mean

private theorem measurePreserving_headTail {n : ℕ} (μ : Fin (n+1) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (fun y : Fin (n+1) → ℝ => (y 0,fun j : Fin n => y j.succ))
      (Measure.pi μ) ((μ 0).prod (Measure.pi fun j : Fin n => μ j.succ)) := by
  convert measurePreserving_piFinSuccAbove μ 0 using 1
  · funext y
    apply Prod.ext rfl
    funext j
    rfl
  · simp only [Fin.zero_succAbove]

private theorem pi_merge_first_two {n : ℕ} (μ : Fin (n+2) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (fun y : Fin (n+2) → ℝ => (y 0+y 1,fun j : Fin n => y j.succ.succ))
      (Measure.pi μ) (((μ 0) ∗ (μ 1)).prod (Measure.pi fun j : Fin n => μ j.succ.succ)) := by
  let R := Measure.pi (fun j : Fin n => μ j.succ.succ)
  let P := Measure.pi μ
  let Q := Measure.pi (fun j : Fin (n+1) => μ j.succ)
  let F (y : Fin (n+2) → ℝ) := (y 0,fun j : Fin (n+1) => y j.succ)
  let G (z : Fin (n+1) → ℝ) := (z 0,fun j : Fin n => z j.succ)
  have hF : MeasurePreserving F P ((μ 0).prod Q) := measurePreserving_headTail μ
  have hG : MeasurePreserving G Q ((μ 1).prod R) := measurePreserving_headTail (fun j => μ j.succ)
  have hmid : MeasurePreserving (Prod.map id G) ((μ 0).prod Q) ((μ 0).prod ((μ 1).prod R)) := by
    refine ⟨measurable_id.prodMap hG.measurable,?_⟩
    rw [← Measure.map_prod_map _ _ measurable_id hG.measurable,Measure.map_id,hG.map_eq]
  let A : ℝ × ℝ × (Fin n → ℝ) ≃ᵐ (ℝ × ℝ) × (Fin n → ℝ) :=
    MeasurableEquiv.prodAssoc.symm
  have hA : MeasurePreserving A ((μ 0).prod ((μ 1).prod R)) (((μ 0).prod (μ 1)).prod R) :=
    (measurePreserving_prodAssoc (μ 0) (μ 1) R).symm
  let add (y : ℝ × ℝ) := y.1+y.2
  have ha : Measurable add := measurable_fst.add measurable_snd
  have hlast : MeasurePreserving (Prod.map add id) (((μ 0).prod (μ 1)).prod R)
      (((μ 0) ∗ (μ 1)).prod R) := by
    refine ⟨ha.prodMap measurable_id,?_⟩
    rw [← Measure.map_prod_map _ _ ha measurable_id,Measure.map_id]
    rfl
  exact hlast.comp (hA.comp (hmid.comp hF))

theorem pi_merge_first_two_lowerTail {n : ℕ} (μ : Fin (n+2) → Measure ℝ)
    (ν : Fin (n+1) → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ j, IsProbabilityMeasure (ν j)]
    (h₀ : ν 0 = (μ 0) ∗ (μ 1)) (h₁ : ∀ j : Fin n, ν j.succ = μ j.succ.succ) (b : ℝ) :
    (Measure.pi μ).real {y : Fin (n+2) → ℝ | ∑ j, y j ≤ b} =
      (Measure.pi ν).real {y : Fin (n+1) → ℝ | ∑ j, y j ≤ b} := by
  let P := Measure.pi μ
  let Q := Measure.pi ν
  let F (y : Fin (n+2) → ℝ) := (y 0+y 1,fun j : Fin n => y j.succ.succ)
  let G (y : Fin (n+1) → ℝ) := (y 0,fun j : Fin n => y j.succ)
  let R := ((μ 0) ∗ (μ 1)).prod (Measure.pi fun j : Fin n => μ j.succ.succ)
  let A := {y : ℝ × (Fin n → ℝ) | y.1+∑ j, y.2 j ≤ b}
  have hA : MeasurableSet A := measurableSet_le
    (measurable_fst.add ((measurable_iidSum n).comp measurable_snd)) measurable_const
  have hF : MeasurePreserving F P R := pi_merge_first_two μ
  have hG : MeasurePreserving G Q R := by
    have h := measurePreserving_headTail ν
    rw [h₀,show (fun j : Fin n => ν j.succ) = (fun j => μ j.succ.succ) from funext h₁] at h
    exact h
  have hf : F ⁻¹' A = {y : Fin (n+2) → ℝ | ∑ j, y j ≤ b} := by
    ext y
    change y 0+y 1+(∑ j : Fin n, y j.succ.succ) ≤ b ↔ (∑ j, y j) ≤ b
    rw [Fin.sum_univ_succ y,Fin.sum_univ_succ (fun j : Fin (n+1) => y j.succ)]
    have h : (0 : Fin (n+1)).succ = (1 : Fin (n+2)) := by rfl
    rw [h,add_assoc]
  have hg : G ⁻¹' A = {y : Fin (n+1) → ℝ | ∑ j, y j ≤ b} := by
    ext y
    change y 0+(∑ j : Fin n, y j.succ) ≤ b ↔ (∑ j, y j) ≤ b
    rw [Fin.sum_univ_succ]
  change P.real _ = Q.real _
  rw [← hf,← hg,← map_measureReal_apply hF.measurable hA,
    ← map_measureReal_apply hG.measurable hA,hF.map_eq,hG.map_eq]

theorem independentLowerTail_merge_first_two {n : ℕ} {m : Fin (n+2) → ℝ}
    (μ : ∀ i, UnitLaw (m i))
    (h₁ : ∀ᵐ y ∂((μ 0).measure.prod (μ 1).measure), y.1+y.2 ≤ 1)
    (b : ℝ) :
    let m' : Fin (n+1) → ℝ := Fin.cons (m 0+m 1) (fun j : Fin n => m j.succ.succ)
    let ν : ∀ j, UnitLaw (m' j) :=
      Fin.cons (α := fun j => UnitLaw (m' j)) ((μ 0).merge (μ 1) h₁) (fun j => μ j.succ.succ)
    independentLowerTail μ b = independentLowerTail ν b := by
  intro m' ν
  unfold independentLowerTail
  apply pi_merge_first_two_lowerTail
  · rfl
  · intro j
    rfl

end Chord
