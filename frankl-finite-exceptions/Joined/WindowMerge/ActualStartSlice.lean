module

public import Joined.WindowMerge.ActualSplitJumpKernel
public import Joined.WindowMerge.MeasurableClipCutoff

@[expose] public section

open Set MeasureTheory
open scoped Interval BigOperators

namespace WindowMerge

noncomputable section

attribute [local instance] startLettersMeasurable startLettersSingleton

open scoped Classical in
theorem actual_start_slice_expectation_integral {n : ℕ}
    (v : Fin (n+1) → Fin 3 → ℝ) (κ L R b u t : ℝ)
    (A : (Fin (n+1) → Fin 3) → Prop) (B : (Fin (n+1) → Fin 3) → ℝ)
    (W W' : ℝ → ℝ) (hbu : b ≤ u) (hd : ∀ a b, IntervalIntegrable W' volume a b → (∫ s in a..b, W' s) = W b-W a)
    (hi : IntervalIntegrable W' volume b u) :
    let μ := Measure.pi (fun j => startOneTripleMeasure (v j) κ L R)
    let C (x : Fin (n+1) → StartOneTriple) := actualStartCutoff A x b u
    let P (x : Fin (n+1) → StartOneTriple) (s : ℝ) := B (fun j => startOneTripleBStrict s (x j) t)
    let J (i : Fin (n+1)) (x : Fin (n+1) → StartOneTriple) :=
      let s := mergeRelativeMarkTime t (x i)
      if (x i).2.1 ≠ 0 ∧ s ∈ Ioc b u ∧ s < C x then
        W s*startBJumpValue x B t i else 0
    Integrable (fun x => P x b) μ →
    (∀ i, Integrable (J i) μ) →
    Integrable (fun q : (Fin (n+1) → StartOneTriple) × ℝ =>
      if q.2 ≤ C q.1 then W' q.2*P q.1 q.2 else 0) (μ.prod (volume.restrict (Ioc b u))) →
    (∫ x, W (C x)*P x (C x) ∂μ) = W b*(∫ x, P x b ∂μ) +
      (∫ s in b..u, ∫ x, if s ≤ C x then W' s*P x s else 0 ∂μ) +
      ∑ i, ∫ x, J i x ∂μ := by
  intro μ C P J hC hJ hprod
  let offset (i : Fin 3) := if i = tripleThird then t else 0
  have hbase (i : Fin (n+1)) := shifted_product_mark_avoidance v κ L R i offset (fun _ => b) measurable_const
  have he (x : StartOneTriple) : mergeRelativeMarkTime t x = x.2.2-offset x.2.1 := by
    by_cases h : x.2.1 = tripleThird <;> simp [mergeRelativeMarkTime,offset,h]
  have hbottom : ∀ᵐ x ∂μ, ∀ i ∈ mergeActiveMarks x, mergeRelativeMarkTime t (x i) ≠ b := by
    rw [Filter.eventually_all]
    intro i
    filter_upwards [hbase i] with x hx hi h
    exact hx ⟨(Finset.mem_filter.mp hi).2,(he (x i)).symm.trans h⟩
  have hor := actual_B_chronological_order_ae v κ L R t
  let K (x : Fin (n+1) → StartOneTriple) (s : ℝ) :=
    if s ≤ C x then W' s*P x s else 0
  have hp : (fun x => W (C x)*P x (C x)) =ᵐ[μ]
      fun x => W b*P x b + (∫ s in b..u, K x s) + ∑ i, J i x := by
    filter_upwards [hbottom,hor] with x hb ho
    exact actual_B_cutoff_pathwise_ibp_integral x B t b u (C x) (parent_clip_cutoff_mem _ b u hbu) ho hb W W' hd hi
  rw [integral_congr_ae hp]
  have hK : Integrable (fun x => ∫ s in b..u, K x s) μ := by
    simp_rw [intervalIntegral.integral_of_le hbu]
    exact hprod.integral_prod_left
  have hCW : Integrable (fun x => W b*P x b) μ := hC.const_mul _
  have hCWK : Integrable (fun x => W b*P x b+∫ s in b..u, K x s) μ := hCW.add hK
  have hsum : Integrable (fun x => ∑ i, J i x) μ := integrable_finsetSum _ (fun i _ => hJ i)
  rw [integral_add hCWK hsum,integral_add hCW hK,integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ => hJ i)]
  simp_rw [intervalIntegral.integral_of_le hbu]
  rw [integral_integral_swap hprod]


open scoped Classical in
/-- Integration by parts in one relative-time slice of the actual
continuous product experiment. The expansion is averaged under
the same law as the random-start read. -/
theorem actual_start_slice_expectation {n : ℕ}
    (v : Fin (n+1) → Fin 3 → ℝ) (κ L R b u t : ℝ)
    (A : (Fin (n+1) → Fin 3) → Prop) (B : (Fin (n+1) → Fin 3) → ℝ)
    (W W' : ℝ → ℝ) (hbu : b ≤ u) (hd : ∀ s, HasDerivAt W (W' s) s)
    (hi : IntervalIntegrable W' volume b u) :
    let μ := Measure.pi (fun j => startOneTripleMeasure (v j) κ L R)
    let C (x : Fin (n+1) → StartOneTriple) := actualStartCutoff A x b u
    let P (x : Fin (n+1) → StartOneTriple) (s : ℝ) := B (fun j => startOneTripleBStrict s (x j) t)
    let J (i : Fin (n+1)) (x : Fin (n+1) → StartOneTriple) :=
      let s := mergeRelativeMarkTime t (x i)
      if (x i).2.1 ≠ 0 ∧ s ∈ Ioc b u ∧ s < C x then
        W s*startBJumpValue x B t i else 0
    Integrable (fun x => P x b) μ →
    (∀ i, Integrable (J i) μ) →
    Integrable (fun q : (Fin (n+1) → StartOneTriple) × ℝ =>
      if q.2 ≤ C q.1 then W' q.2*P q.1 q.2 else 0) (μ.prod (volume.restrict (Ioc b u))) →
    (∫ x, W (C x)*P x (C x) ∂μ) = W b*(∫ x, P x b ∂μ) +
      (∫ s in b..u, ∫ x, if s ≤ C x then W' s*P x s else 0 ∂μ) +
      ∑ i, ∫ x, J i x ∂μ := by
  exact actual_start_slice_expectation_integral v κ L R b u t A B W W' hbu
    (fun a b h => intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) h) hi

end
end WindowMerge
