module

public import West.Weight

/-! # Computing penalties on restrictions with coincident traces -/

public section
namespace Papers.arxiv_2606_16921
open _root_.Papers.arxiv_2606_16921.Hypergraph

theorem penalty_trace_eq {V : Type*} [Finite V] (H : Hypergraph V) (f : Set V → ℝ) (K : Set V) :
    penalty (traceSubtype H K) (traceWeight H K f) =
      ∑ e ∈ edgeFinset H, cost (e ∩ K).ncard * f e := by
  classical
  let t : Set V → Set K := fun e ↦ Subtype.val ⁻¹' e
  let s := (edgeFinset H).filter fun e ↦ (e ∩ K).Nonempty
  let T := edgeFinset (traceSubtype H K)
  have ht : ∀ e ∈ s, t e ∈ T := by
    intro e he
    obtain ⟨h, x, hx, hxK⟩ := Finset.mem_filter.mp he
    exact mem_edgeFinset.mpr (mem_traceSubtype_edgeSet_iff.mpr
      ⟨⟨⟨x, hxK⟩, hx⟩, e, mem_edgeFinset.mp h, rfl⟩)
  calc
    _ = ∑ a ∈ T, ∑ e ∈ s.filter (fun e ↦ t e = a), cost (t e).ncard * f e := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      obtain ⟨⟨x, hx⟩, _⟩ := mem_traceSubtype_edgeSet_iff.mp (mem_edgeFinset.mp ha)
      rw [traceWeight_def, Finset.mul_sum]
      refine Finset.sum_congr ?_ fun e he ↦ ?_
      · ext e
        simp only [s, Finset.mem_filter]
        constructor
        · rintro ⟨he, heq⟩
          exact ⟨⟨he, x.val, show x ∈ Subtype.val ⁻¹' e from heq.symm ▸ hx, x.property⟩, heq⟩
        · exact fun h ↦ ⟨h.1.1, h.2⟩
      · rw [show t e = a from (Finset.mem_filter.mp he).2]
    _ = ∑ e ∈ s, cost (t e).ncard * f e := Finset.sum_fiberwise_of_maps_to ht _
    _ = ∑ e ∈ s, cost (e ∩ K).ncard * f e := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hi : Subtype.val '' t e = e ∩ K := by
        ext x
        exact ⟨fun ⟨y, hy, heq⟩ ↦ heq ▸ (show y.val ∈ e ∩ K from ⟨hy, y.property⟩),
          fun hx ↦ ⟨⟨x, hx.2⟩, hx.1, rfl⟩⟩
      rw [← hi, Set.ncard_image_of_injective _ Subtype.val_injective]
    _ = _ := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun e he hn ↦ ?_
      have heq := Set.not_nonempty_iff_eq_empty.mp
        (fun hh ↦ hn (Finset.mem_filter.mpr ⟨he, hh⟩) : ¬ (e ∩ K).Nonempty)
      simp [heq, cost]

end Papers.arxiv_2606_16921
