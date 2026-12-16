module

public import Papers.arxiv_2606_16921.Defs

/-! # Weighted penalties for traces of rank-three covers -/

@[expose] public section
namespace Papers.arxiv_2606_16921
open _root_.Papers.arxiv_2606_16921.Hypergraph

noncomputable def cost (n : ℕ) : ℝ :=
  if n = 1 then 1 else if n = 2 then 2 / 3 else 0

lemma cost_nonneg (n : ℕ) : 0 ≤ cost n := by
  unfold cost
  split_ifs <;> norm_num

variable {V : Type*} [Finite V] {H : Hypergraph V} {f : Set V → ℝ}

noncomputable def penalty (H : Hypergraph V) (f : Set V → ℝ) : ℝ :=
  ∑ e ∈ edgeFinset H, cost e.ncard * f e

lemma penalty_nonneg (hf : IsExactFracEdgeCover H f) : 0 ≤ penalty H f :=
  Finset.sum_nonneg fun e he ↦ mul_nonneg (cost_nonneg _) (hf.1 e (mem_edgeFinset.mp he))

open Classical in
lemma penalty_trace_le (_hrank : HasMaxRankLe H 3) (hf : IsExactFracEdgeCover H f) (K : Set V) :
    penalty (traceSubtype H K) (traceWeight H K f) ≤
      ∑ e ∈ (edgeFinset H).filter (fun e ↦ (e ∩ K).Nonempty),
        (cost e.ncard * f e + if (e \ K).Nonempty then f e else 0) := by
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
    _ ≤ _ := by
      refine Finset.sum_le_sum fun e he ↦ ?_
      have h := hf.1 e (mem_edgeFinset.mp (Finset.mem_filter.mp he).1)
      split_ifs with hcross
      · have hc : cost (t e).ncard ≤ 1 := by unfold cost; split_ifs <;> norm_num
        exact (mul_le_of_le_one_left h hc).trans (le_add_of_nonneg_left
          (mul_nonneg (cost_nonneg _) h))
      · have him : Subtype.val '' t e = e := by
          ext x
          exact ⟨fun ⟨y, hy, heq⟩ ↦ heq ▸ (show y.val ∈ e from hy),
            fun hx ↦ ⟨⟨x, by by_contra hh; exact hcross ⟨x, hx, hh⟩⟩, hx, rfl⟩⟩
        have hc : (t e).ncard = e.ncard :=
          (Set.ncard_image_of_injective (t e) Subtype.val_injective).symm.trans (congrArg _ him)
        rw [hc, add_zero]

end Papers.arxiv_2606_16921
