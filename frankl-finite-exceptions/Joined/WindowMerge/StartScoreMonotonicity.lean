module

public import Joined.WindowMerge.ActualStartStep

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace WindowMerge

noncomputable section

attribute [local instance] startLettersMeasurable startLettersSingleton

/-- Each supported AB or BO mark moves the larger pre-mark score
to the right edge. -/
theorem start_strict_gap_ae (v : Fin 3 → ℝ) (κ L R : ℝ) :
    ∀ᵐ x ∂startOneTripleMeasure v κ L R,
      ((x.2.1 = tripleSecond → v (x.1 1) < v (x.1 0)) ∧
        (x.2.1 = tripleThird → v (x.1 2) < v (x.1 1))) := by
  let S : Set StartOneTriple :=
    {x | ¬((x.2.1 = tripleSecond → v (x.1 1) < v (x.1 0)) ∧
      (x.2.1 = tripleThird → v (x.1 2) < v (x.1 1)))}
  have hm (a : Fin 3) : Measurable (fun x : StartOneTriple => v (x.1 a)) :=
    (measurable_of_finite (fun e : StartLetters => v (e a))).comp measurable_fst
  have hslot : Measurable (fun x : StartOneTriple => x.2.1) :=
    measurable_fst.comp measurable_snd
  have hS : MeasurableSet S := by
    let U := {x : StartOneTriple | x.2.1 = tripleSecond}
    let V := {x : StartOneTriple | x.2.1 = tripleThird}
    let T := {x : StartOneTriple | v (x.1 1) < v (x.1 0)}
    let K := {x : StartOneTriple | v (x.1 2) < v (x.1 1)}
    have he : S = ((Uᶜ ∪ T) ∩ (Vᶜ ∪ K))ᶜ := by
      ext x
      simp only [S,U,V,T,K,mem_setOf_eq,mem_compl_iff,mem_inter_iff,mem_union]
      tauto
    rw [he]
    exact (((measurableSet_eq_fun hslot measurable_const).compl.union (measurableSet_lt (hm 1) (hm 0))).inter
      ((measurableSet_eq_fun hslot measurable_const).compl.union (measurableSet_lt (hm 2) (hm 1)))).compl
  rw [ae_iff]
  change startOneTripleMeasure v κ L R S = 0
  unfold startOneTripleMeasure
  rw [← Measure.sum_fintype,Measure.sum_apply _ hS,tsum_fintype]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [← Measure.sum_fintype,Measure.sum_apply _ hS,tsum_fintype]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  have hF : tripleFirst = (0 : Fin 3) := by decide
  have hA : tripleSecond = (1 : Fin 3) := by decide
  have hB : tripleThird = (2 : Fin 3) := by decide
  have hmap : Measurable (startBranchEmbedding e j) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  rw [scaleContinuousMarks,smul_apply,smul_eq_mul,Measure.map_apply hmap hS]
  rcases hj j with rfl | rfl | rfl
  · have he : (startBranchEmbedding e 0) ⁻¹' S = ∅ := by
      ext y
      simp [S,startBranchEmbedding,hA,hB]
    rw [he,measure_empty,mul_zero]
  · by_cases h : v (e 1) < v (e 0)
    · have he : (startBranchEmbedding e 1) ⁻¹' S = ∅ := by
        ext y
        simp [S,startBranchEmbedding,hA,hB,h]
      rw [he,measure_empty,mul_zero]
    · have he : startBranchWeight v κ L R e 1 = 0 := by
        simp [startBranchWeight,hF,hA,hB,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
      simp [he]
  · by_cases h : v (e 2) < v (e 1)
    · have he : (startBranchEmbedding e 2) ⁻¹' S = ∅ := by
        ext y
        simp [S,startBranchEmbedding,hA,hB,h]
      rw [he,measure_empty,mul_zero]
    · have he : startBranchWeight v κ L R e 2 = 0 := by
        simp [startBranchWeight,hF,hA,hB,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
      simp [he]

theorem start_positive_gap_ae (v : Fin 3 → ℝ) (κ L R : ℝ) :
    ∀ᵐ x ∂startOneTripleMeasure v κ L R,
      ((x.2.1 = tripleSecond → v (x.1 1) ≤ v (x.1 0)) ∧
        (x.2.1 = tripleThird → v (x.1 2) ≤ v (x.1 1))) := by
  filter_upwards [start_strict_gap_ae v κ L R] with x hx
  exact ⟨fun h => (hx.1 h).le,fun h => (hx.2 h).le⟩

/-- At fixed aggregate time, delaying the AB start cannot lower the
middle-row score. At fixed start, increasing relative time cannot
raise that score. -/
theorem start_middle_score_monotone (v : Fin 3 → ℝ) (x : StartOneTriple)
    (hab : x.2.1 = tripleSecond → v (x.1 1) ≤ v (x.1 0))
    (hbo : x.2.1 = tripleThird → v (x.1 2) ≤ v (x.1 1)) :
    (∀ z : ℝ, Monotone (fun s => v (startOneTripleBStrict s x (z-s)))) ∧
    (∀ s : ℝ, Antitone (fun t => v (startOneTripleBStrict s x t))) := by
  have he : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  have hA : tripleSecond = (1 : Fin 3) := by decide
  have hB : tripleThird = (2 : Fin 3) := by decide
  rcases he x.2.1 with h | h | h
  · constructor <;> intro _ _ _ _ <;> simp [startOneTripleBStrict,hA,hB,h]
  · constructor
    · intro z a b hab'
      have hg := hab (h.trans hA.symm)
      simp only [startOneTripleBStrict,hA,hB,h,true_and,show (1:Fin 3) ≠ 2 by decide,
        false_and,ite_false]
      by_cases ha : x.2.2 < a
      · simp [ha,ha.trans_le hab']
      · by_cases hb : x.2.2 < b
        · simpa [ha,hb,tripleFirst,tripleSecond] using hg
        · simp [ha,hb]
    · intro z a b hab'
      simp [startOneTripleBStrict,hA,hB,h]
  · constructor
    · intro z a b hab'
      simp [startOneTripleBStrict,hA,hB,h,show a+(z-a)=z by ring,show b+(z-b)=z by ring]
    · intro z a b hab'
      have hg := hbo (h.trans hB.symm)
      simp only [startOneTripleBStrict,hA,hB,h,show (2:Fin 3) ≠ 1 by decide,
        false_and,ite_false,true_and]
      by_cases ha : x.2.2 < z+a
      · simp [ha,ha.trans_le (by linarith : z+a ≤ z+b)]
      · by_cases hb : x.2.2 < z+b
        · simpa [ha,hb,tripleSecond,tripleThird] using hg
        · simp [ha,hb]

end
end WindowMerge
