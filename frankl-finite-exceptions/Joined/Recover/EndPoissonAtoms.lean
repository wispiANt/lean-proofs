module

public import Joined.Recover.EndPoissonRates
public import Joined.Recover.EndTypeAtoms

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace Window.Recover

theorem isProbabilityMeasure_endPoissonLaw (r B : ℕ) :
    IsProbabilityMeasure (endPoissonLaw r B) := by
  let rate (c : EndCell B) : ℝ≥0 := ⟨(endCut r B (c.2.val+1)-endCut r B c.2.val : ℕ)/(r : ℝ),
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
  let m (c : EndCell B) : Measure ℕ := poissonMeasure (rate c)
  haveI (c : EndCell B) : IsProbabilityMeasure (m c) := by unfold m; infer_instance
  change IsProbabilityMeasure ((Measure.pi m).map encodeEndCounts)
  infer_instance

theorem endPoissonLaw_atom (r B : ℕ) (q : EndCell B → Fin (4*B+1)) :
    (endPoissonLaw r B).real {some q} =
      if (∑ c, (q c).val) ≤ 4*B then
        ∏ c : EndCell B, let x := ((endCut r B (c.2.val+1)-endCut r B c.2.val : ℕ) : ℝ)/r
          Real.exp (-x)*x^(q c).val/(q c).val.factorial
      else 0 := by
  have hT (z : EndCell B → ℕ) :
      z ∈ (encodeEndCounts : (EndCell B → ℕ) → EndType B) ⁻¹' {some q} ↔
        (∑ c, z c) ≤ 4*B ∧ ∀ c, z c = (q c).val :=
    encodeEndCounts_some z q
  let rate (c : EndCell B) : ℝ≥0 := ⟨(endCut r B (c.2.val+1)-endCut r B c.2.val : ℕ)/(r : ℝ),
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
  let m (c : EndCell B) : Measure ℕ := poissonMeasure (rate c)
  haveI (c : EndCell B) : IsProbabilityMeasure (m c) := by unfold m; infer_instance
  change (((Measure.pi m).map encodeEndCounts) {some q}).toReal = _
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  split_ifs with hq
  · have h : (encodeEndCounts : (EndCell B → ℕ) → EndType B) ⁻¹' {some q} =
        {fun c => (q c).val} := by
      ext z
      rw [hT,Set.mem_singleton_iff]
      exact ⟨fun hz => funext hz.2,by rintro rfl; exact ⟨hq,fun _ => rfl⟩⟩
    rw [h,Measure.pi_singleton,ENNReal.toReal_prod]
    apply prod_congr rfl
    intro c _
    exact poissonMeasure_real_singleton _ _
  · have h : (encodeEndCounts : (EndCell B → ℕ) → EndType B) ⁻¹' {some q} = ∅ := by
      ext z
      rw [hT,Set.mem_empty_iff_false]
      exact ⟨fun ⟨hz,he⟩ => hq (by simpa only [he] using hz),False.elim⟩
    rw [h,measure_empty,ENNReal.toReal_zero]

theorem endTypeLaw_impossible (a : Parameters) (B : ℕ) (q : EndCell B → Fin (4*B+1))
    (hq : ¬ (∑ c, (q c).val) ≤ 4*B) : (endTypeLaw a B).real {some q} = 0 := by
  have h : (rowEndType a.r B : Row a.n → EndType B) ⁻¹' {some q} = ∅ := by
    ext X
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_empty_iff_false,rowEndType,
      encodeEndCounts_some]
    exact ⟨fun ⟨hz,he⟩ => hq (by simpa only [he] using hz),False.elim⟩
  unfold endTypeLaw Measure.real
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,h,measure_empty,ENNReal.toReal_zero]

set_option maxHeartbeats 400000 in
theorem endPoissonLaw_atom_limit (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    {B : ℕ} (hB : 0 < B) (q : EndCell B → Fin (4*B+1)) (hq : (∑ c, (q c).val) ≤ 4*B) :
    Tendsto (fun i => (endPoissonLaw (r i) B).real {some q}) atTop
      (𝓝 (∏ c : EndCell B, Real.exp (-(1/(B : ℝ)))*(1/(B : ℝ))^(q c).val/(q c).val.factorial)) := by
  let x (i : ℕ) (c : EndCell B) := ((endCut (r i) B (c.2.val+1)-endCut (r i) B c.2.val : ℕ) : ℝ)/(r i : ℝ)
  have h (c : EndCell B) : Tendsto (fun i => Real.exp (-(x i c))*(x i c)^(q c).val/(q c).val.factorial)
      atTop (𝓝 (Real.exp (-(1/(B : ℝ)))*(1/(B : ℝ))^(q c).val/(q c).val.factorial)) := by
    have hi := endCell_rate_limit r hr hB c.2.val
    exact (((Real.continuous_exp.continuousAt.tendsto.comp hi.neg).mul (hi.pow (q c).val)).div_const ((q c).val.factorial : ℝ))
  refine (tendsto_finsetProd univ (fun c _ => h c)).congr ?_
  intro i
  exact ((endPoissonLaw_atom (r i) B q).trans (ite_eq_left hq)).symm

end Window.Recover
