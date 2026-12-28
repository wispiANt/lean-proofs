module

public import BoundProof.Bounded45.Inputs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-! Transport the two challenge hypotheses to a small sample space, without
specializing the universes of the theorem statements being proved. -/

namespace Bounded45

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators

universe u

theorem inequalityI_small (hI : InequalityI.{u}) : InequalityI.{0} := by
  intro Ω _ P _ d hd c l μ hc hl Y hm hi hY hsupport hmean
  let E : ULift.{u} Ω ≃ᵐ Ω := MeasurableEquiv.ulift
  let Q := P.map E.symm
  let Z (i : Fin d) := Y i ∘ E
  have hE : MeasurePreserving E Q P := by
    refine ⟨E.measurable, ?_⟩
    rw [show Q = P.map E.symm from rfl, Measure.map_map E.measurable E.symm.measurable]
    simp [Function.comp_def]
  have hQ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff E.symm.measurable.aemeasurable).mpr inferInstance
  have hZ (i : Fin d) : Measurable (Z i) := (hm i).comp E.measurable
  have hMap {β : Type} [MeasurableSpace β] {f : Ω → β} (hf : Measurable f) :
      Q.map (f ∘ E) = P.map f := by
    rw [← Measure.map_map hf E.measurable, hE.map_eq]
  have hind : iIndepFun Z Q := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hZ i).aemeasurable)]
    have hj : Measurable (fun x : Ω => fun i => Y i x) := measurable_pi_iff.2 hm
    change Q.map ((fun x : Ω => fun i => Y i x) ∘ E) = _
    rw [hMap hj]
    have hzMap (i : Fin d) : Q.map (Z i) = P.map (Y i) := hMap (hm i)
    simp only [hzMap]
    exact (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).1 hi
  have hLaw (i j : Fin d) : Q.map (Z i) = Q.map (Z j) := by
    change Q.map (Y i ∘ E) = Q.map (Y j ∘ E)
    rw [hMap (hm i), hMap (hm j), hY i j]
  have hSupp (i : Fin d) : ∀ᵐ x ∂Q, Z i x ∈ Set.Icc (0 : ℝ) 1 := by
    have ha := hsupport i
    rw [← hE.map_eq] at ha
    exact (ae_map_iff E.measurable.aemeasurable
      ((hm i) measurableSet_Icc)).1 ha
  have hMean (i : Fin d) : (∫ x, Z i x ∂Q) = μ := by
    rw [show Z i = fun x => Y i (E x) from rfl, hE.integral_comp' (Y i), hmean i]
  have h := hI Q hd hc hl Z hZ hind hLaw hSupp hMean
  let b : ℝ := d * μ / c - l
  have hset : MeasurableSet {x : Ω | ∑ i, Y i x ≤ b} :=
    measurableSet_le (Finset.measurable_sum _ fun _ _ => hm _) measurable_const
  have hreal : Q.real {x | ∑ i, Z i x ≤ b} = P.real {x | ∑ i, Y i x ≤ b} := by
    rw [← hE.map_eq]
    simp only [Measure.real, Measure.map_apply E.measurable hset, Set.preimage_ofPred_eq, Z,
      Function.comp_apply]
  change Q.real {x | ∑ i, Z i x ≤ b} ≤ _ ∧ _ at h
  rw [hreal] at h
  refine ⟨h.1, fun hpos heq => ?_⟩
  obtain ⟨h01, hK⟩ := h.2 hpos heq
  refine ⟨fun i => ?_, hK⟩
  have hs : MeasurableSet {x : Ω | Y i x ∈ ({0, 1} : Set ℝ)} :=
    hm i ((measurableSet_singleton (1 : ℝ)).insert 0)
  rw [← hE.map_eq]
  exact (ae_map_iff E.measurable.aemeasurable hs).2 (h01 i)

theorem inequalityIP_small (hIP : InequalityIP.{u}) : InequalityIP.{0} := by
  intro Ω _ P _ c l hc hl ν hsupp hfin S hS hb
  let E : ULift.{u} Ω ≃ᵐ Ω := MeasurableEquiv.ulift
  let Q := P.map E.symm
  have hE : MeasurePreserving E Q P := by
    refine ⟨E.measurable, ?_⟩
    rw [show Q = P.map E.symm from rfl, Measure.map_map E.measurable E.symm.measurable]
    simp [Function.comp_def]
  have hQ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff E.symm.measurable.aemeasurable).mpr inferInstance
  have hZ : Chord.PoissonSum Q c ν (S ∘ E) := by
    refine ⟨hS.1.comp E.measurable, ?_, ?_⟩
    · have h := hS.2.1
      rw [← hE.map_eq] at h
      exact (ae_map_iff E.measurable.aemeasurable
        (measurableSet_le measurable_const hS.1)).1 h
    · intro t ht
      exact (hE.integral_comp' (fun x => Real.exp (-t * S x))).trans (hS.2.2 t ht)
  have h := hIP Q hc hl ν hsupp hfin (S ∘ E) hZ hb
  let b := (∫ w, w ∂ν) - l
  have hreal : Q.real {x | (S ∘ E) x ≤ b} = P.real {x | S x ≤ b} := by
    rw [← hE.map_eq]
    simp only [Measure.real, Measure.map_apply E.measurable
      (measurableSet_le hS.1 measurable_const), Set.preimage_ofPred_eq, Function.comp_apply]
  change Q.real {x | (S ∘ E) x ≤ b} ≤ _ ∧ _ at h
  rwa [hreal] at h


end Bounded45
