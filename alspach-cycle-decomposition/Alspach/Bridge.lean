module

public import Alspach.Circulant

@[expose] public section

/-!
# Bridge to the fixed public statement

`IsCycleDecomp G cs` (the statement's predicate, counts with multiplicity) is exactly
`IsDecomp G.edgeFinset cs` (this API's predicate, a duplicate-free edge list covering `E`).
Relabelling: a decomposition of `K_V` on any finite `V` gives the statement's decomposition of
`completeGraph (Fin (card V))` with the same lengths.
-/

namespace Alspach

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- The statement's predicate is this API's `IsDecomp` on the edge finset. -/
theorem isCycleDecomp_iff_isDecomp (G : SimpleGraph V) [Fintype G.edgeSet]
    (cs : List (List V)) : IsCycleDecomp G cs ↔ IsDecomp G.edgeFinset cs := by
  constructor
  · rintro ⟨h1, h2⟩
    have hsub : ∀ e ∈ edgesOf cs, e ∈ G.edgeSet := by
      intro e he
      obtain ⟨c, hc, hec⟩ := mem_edgesOf.1 he
      exact (h1 c hc).2 e hec
    refine ⟨⟨fun c hc => (h1 c hc).1, ?_,
      fun e he => SimpleGraph.mem_edgeFinset.2 (hsub e he)⟩, ?_⟩
    · rw [List.nodup_iff_count_le_one]
      intro e
      by_cases he : e ∈ edgesOf cs
      · exact (h2 e (hsub e he)).le
      · have h0 := List.count_eq_zero.2 he
        omega
    · intro e he
      have h3 : (edgesOf cs).count e = 1 := h2 e (SimpleGraph.mem_edgeFinset.1 he)
      exact List.count_pos_iff.1 (by omega)
  · intro h
    refine ⟨fun c hc => ⟨h.isCycle c hc, fun e he =>
      SimpleGraph.mem_edgeFinset.1 (h.subset e (mem_edgesOf.2 ⟨c, hc, he⟩))⟩, ?_⟩
    intro e he
    exact List.count_eq_one_of_mem h.nodup (h.cover e (SimpleGraph.mem_edgeFinset.2 he))

theorem edgeFinset_completeGraph [Fintype V] :
    (completeGraph V).edgeFinset = completeEdges V := by
  ext e
  rw [SimpleGraph.mem_edgeFinset]
  exact (mem_completeEdges_iff e).symm

/-- For complete graphs: the statement's predicate is `IsDecomp (completeEdges V)`. -/
theorem isCycleDecomp_complete_iff [Fintype V] (cs : List (List V)) :
    IsCycleDecomp (completeGraph V) cs ↔ IsDecomp (completeEdges V) cs := by
  rw [isCycleDecomp_iff_isDecomp, edgeFinset_completeGraph]

/-- Necessity, decomposition half: lengths lie in `[3, n]` and sum to `n(n-1)/2`. -/
theorem IsCycleDecomp.lengths_complete {n : ℕ} {cs : List (List (Fin n))}
    (h : IsCycleDecomp (completeGraph (Fin n)) cs) :
    (∀ m ∈ cs.map List.length, 3 ≤ m ∧ m ≤ n) ∧
      (cs.map List.length).sum = n * (n - 1) / 2 := by
  have h' := (isCycleDecomp_complete_iff cs).1 h
  refine ⟨?_, ?_⟩
  · intro m hm
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hm
    have := h'.toIsPacking.length_le hc
    rwa [Fintype.card_fin] at this
  · rw [h'.sum_length, card_completeEdges, Fintype.card_fin, Nat.choose_two_right]

end Alspach
