module

public import Joined.SectionDiscard
public import Joined.SectionTypedCoupling

@[expose] public section

/-! The discarded count threshold under the original uniform row law. -/

open Set Finset Finite MeasureTheory ProbabilityTheory LastTools
open scoped ENNReal
noncomputable section

namespace Diffuse

theorem sectionFiberPMF_toMeasure_map {X T : Type*} [Fintype X] [Fintype T] [DecidableEq T]
    [MeasurableSpace T] [DiscreteMeasurableSpace T] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (A : Finset X) (hA : A.Nonempty) (type : X → T) :
    (sectionFiberPMF A hA type).toMeasure = (Measure.uniformOfFinset A).map type := by
  apply Measure.ext_of_singleton
  intro t
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rfl

theorem section_uniform_discard_mass (B r M d : ℕ) (hr : 0 < r)
    (hd : d ≤ 2*B*r+M) (hp : (d:ℝ)/(2*B*r+M:ℕ) ≤ (3/2)/(r:ℝ)) :
    let U : Finset (Fin (2*B*r) ⊕ Fin M) := univ
    (Measure.uniformOfFinset (U.powersetCard d)).real {X | 4*B < X.toLeft.card} ≤
      if B = 0 then 0 else Real.exp (-(B:ℝ)/7) := by
  classical
  intro U
  by_cases hB : B = 0
  · subst B
    have he : {X : Finset (Fin (2*0*r) ⊕ Fin M) | 4*0 < X.toLeft.card} = ∅ := by
      ext X
      have hX : X.toLeft = ∅ := Finset.eq_empty_of_forall_notMem
        (fun i _ => Fin.elim0 (Fin.cast (by simp) i))
      simp [hX]
    rw [he, measureReal_empty]
    simp
  rw [if_neg hB]
  let E : Finset (Fin (2*B*r) ⊕ Fin M) := (univ : Finset (Fin (2*B*r))).map .inl
  have hU : U.card = 2*B*r+M := by unfold U; simp
  have hE : E.card = 2*B*r := by unfold E; simp
  have hInt (X : Finset (Fin (2*B*r) ⊕ Fin M)) : X ∩ E = X.toLeft.map .inl := by
    ext (i | j) <;> simp [E]
  have hc (X : Finset (Fin (2*B*r) ⊕ Fin M)) : (X ∩ E).card = X.toLeft.card := by
    rw [hInt,card_map]
  have h := section_discard_tail (show E ⊆ U from subset_univ _) d B r
    (by rwa [hU]) hr hE (by rwa [hU])
  rw [measureReal_def,Measure.uniformOfFinset_apply,ENNReal.toReal_div,card_powersetCard]
  simp only [sprob,hc,smean_eq] at h
  have hSum : (∑ x ∈ U.powersetCard d, (if 4*B < x.toLeft.card then (1:ℝ) else 0)) =
      ((U.powersetCard d).filter (fun x => 4*B < x.toLeft.card)).card := by
    rw [← sum_filter]
    simp
  rw [hSum] at h
  simpa only [Set.mem_ofPred_eq,ENNReal.toReal_natCast] using h

theorem section_type_discard_mass {T : Type*} [Fintype T] [DecidableEq T]
    [MeasurableSpace T] [DiscreteMeasurableSpace T] (B r M d : ℕ) (hr : 0 < r)
    (hd : d ≤ 2*B*r+M) (hp : (d:ℝ)/(2*B*r+M:ℕ) ≤ (3/2)/(r:ℝ))
    (type : Finset (Fin (2*B*r)) → T) (discard : Finset T)
    (hType : ∀ X, type X ∈ discard ↔ 4*B < X.card)
    (hA : ((univ : Finset (Fin (2*B*r) ⊕ Fin M)).powersetCard d).Nonempty) :
    let A := ((univ : Finset (Fin (2*B*r) ⊕ Fin M)).powersetCard d)
    (sectionFiberPMF A hA (fun X => type X.toLeft)).toMeasure.real discard ≤
      if B = 0 then 0 else Real.exp (-(B:ℝ)/7) := by
  classical
  intro A
  rw [sectionFiberPMF_toMeasure_map, measureReal_def,
    Measure.map_apply Measurable.of_discrete (MeasurableSet.of_discrete : MeasurableSet (↑discard : Set T))]
  have hPre : (fun X : Finset (Fin (2*B*r) ⊕ Fin M) => type X.toLeft) ⁻¹' ↑discard =
      {X | 4*B < X.toLeft.card} := Set.ext fun _ => hType _
  rw [hPre]
  exact section_uniform_discard_mass B r M d hr hd hp

end Diffuse
