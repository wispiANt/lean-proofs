module

public import Joined.WindowMerge.StrictStartPath

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace WindowMerge

noncomputable section

attribute [local instance] startLettersMeasurable startLettersSingleton

/-- A marked coordinate has no atom even when its time is shifted by
an offset that depends on the edge. -/
theorem shifted_mark_time_null (v : Fin 3 → ℝ) (κ L R u : ℝ)
    (offset : Fin 3 → ℝ) :
    startOneTripleMeasure v κ L R
      {x | x.2.1 ≠ 0 ∧ x.2.2-offset x.2.1 = u} = 0 := by
  have hs : {x : StartOneTriple | x.2.1 ≠ 0 ∧ x.2.2-offset x.2.1 = u} ⊆
      ⋃ j : {k : Fin 3 // k ≠ 0}, {x : StartOneTriple | x.2.1 = j.val ∧ x.2.2 = u+offset j.val} := by
    intro x hx
    refine mem_iUnion.2 ⟨⟨x.2.1,hx.1⟩,rfl,?_⟩
    change x.2.2 = u+offset x.2.1
    exact sub_eq_iff_eq_add.mp hx.2
  exact le_antisymm ((measure_mono hs).trans ((measure_iUnion_le _).trans_eq (by
    simp_rw [fun j : {k : Fin 3 // k ≠ 0} =>
      start_one_triple_mark_time_null v κ L R (u+offset j.val) j.val j.2]
    simp))) bot_le

/-- Independent marked triples have distinct shifted times almost
surely. The comparison time may be any measurable function of the
other triples. -/
theorem shifted_product_mark_avoidance {n : ℕ} (v : Fin (n+1) → Fin 3 → ℝ)
    (κ L R : ℝ) (i : Fin (n+1)) (offset : Fin 3 → ℝ)
    (U : (Fin n → StartOneTriple) → ℝ) (hU : Measurable U) :
    ∀ᵐ x ∂Measure.pi (fun j => startOneTripleMeasure (v j) κ L R),
      ¬((x i).2.1 ≠ 0 ∧ (x i).2.2-offset (x i).2.1 = U (fun j => x (i.succAbove j))) := by
  let μ : Fin (n+1) → Measure StartOneTriple := fun j => startOneTripleMeasure (v j) κ L R
  let ν := Measure.pi (fun j => μ (i.succAbove j))
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => StartOneTriple) i
  have (j : Fin (n+1)) : SigmaFinite (μ j) := inferInstanceAs
    (SigmaFinite (startOneTripleMeasure (v j) κ L R))
  have hE : MeasurePreserving E (Measure.pi μ) ((μ i).prod ν) :=
    measurePreserving_piFinSuccAbove μ i
  let S : Set (StartOneTriple × (Fin n → StartOneTriple)) :=
    {p | p.1.2.1 ≠ 0 ∧ p.1.2.2-offset p.1.2.1 = U p.2}
  have hslot : Measurable (fun p : StartOneTriple × (Fin n → StartOneTriple) => p.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have htime : Measurable (fun p : StartOneTriple × (Fin n → StartOneTriple) => p.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hS : MeasurableSet S := ((measurableSet_eq_fun hslot measurable_const).compl).inter
    (measurableSet_eq_fun (htime.sub ((measurable_of_finite offset).comp hslot)) (hU.comp measurable_snd))
  have hnull : ((μ i).prod ν) S = 0 := by
    rw [Measure.prod_apply_symm hS]
    have he (z : Fin n → StartOneTriple) :
        (μ i) ((fun x => (x,z)) ⁻¹' S) = 0 :=
      shifted_mark_time_null (v i) κ L R (U z) offset
    simp only [he,lintegral_zero]
  have hh : ∀ᵐ p ∂(μ i).prod ν, p ∉ S := by
    rw [ae_iff]
    simpa using hnull
  exact hE.quasiMeasurePreserving.ae hh

end
end WindowMerge
