module

public import Brualdi.Transfer.Bins

@[expose] public section

namespace BipartiteFeedback

open Brualdi.Partition Finset

variable {r c m : ℕ}

/-- A cycle in one bin is a nonempty cycle of the full graph. Every arc
still records its bin through the allocation of its row endpoint. -/
private theorem bin_cycle {P N : Fin c → Finset (Fin r)}
    {f : Alloc r m} {k : Fin m} {S}
    (hS : S ∈ cycleFamily (restrictRows f k P) (restrictRows f k N)) :
    S ∈ cycleFamily P N ∧ S.Nonempty ∧
      ∀ e ∈ S, Arc (restrictRows f k P) (restrictRows f k N) e.1 e.2 := by
  classical
  unfold cycleFamily at hS
  obtain ⟨n, v, hn, hv, hi, ha, rfl⟩ := (mem_filter.mp hS).2
  refine ⟨mem_filter.mpr ⟨mem_univ _, n, v, hn, hv, hi, ?_, rfl⟩, ?_, ?_⟩
  · intro t ht
    have h := ha t ht
    cases hu : v t <;> cases hw : v (t+1) <;> rw [hu, hw] at h
    · exact h
    · exact (mem_filter.mp h).1
    · exact (mem_filter.mp h).1
    · exact h
  · exact ⟨_, mem_image_of_mem _ (mem_range.mpr (by omega : 0 < n))⟩
  · intro e he
    obtain ⟨t, ht, rfl⟩ := mem_image.mp he
    exact ha t (mem_range.mp ht)

/-- Two cycles sharing an arc must lie in the same row bin, even though
every bin has access to the same set of columns. -/
private theorem bin_of_shared_arc {P N : Fin c → Finset (Fin r)}
    {f : Alloc r m} {i j : Fin m} {S T}
    (hS : S ∈ cycleFamily (restrictRows f i P) (restrictRows f i N))
    (hT : T ∈ cycleFamily (restrictRows f j P) (restrictRows f j N))
    {e} (hs : e ∈ S) (ht : e ∈ T) : i = j := by
  have hi := (bin_cycle hS).2.2 e hs
  have hj := (bin_cycle hT).2.2 e ht
  rcases e with ⟨u | x, v | y⟩
  · exact False.elim hi
  · exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
  · exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
  · exact False.elim hi

/-- Pool arc-disjoint cycle packings over a partition of the rows without
losing any cycles. Empty bins require no special treatment. -/
theorem pool_cycles (P N : Fin c → Finset (Fin r)) (f : Alloc r m)
    (Z : Fin m → Finset (Finset ((Fin r ⊕ Fin c) × (Fin r ⊕ Fin c))))
    (hz : ∀ k, Z k ⊆ cycleFamily (restrictRows f k P) (restrictRows f k N))
    (hd : ∀ k, (Z k : Set (Finset ((Fin r ⊕ Fin c) × (Fin r ⊕ Fin c)))).Pairwise Disjoint) :
    ∃ U : Finset (Finset ((Fin r ⊕ Fin c) × (Fin r ⊕ Fin c))),
      U ⊆ cycleFamily P N ∧
      (U : Set (Finset ((Fin r ⊕ Fin c) × (Fin r ⊕ Fin c)))).Pairwise Disjoint ∧
      U.card = ∑ k, (Z k).card := by
  refine ⟨univ.biUnion Z, ?_, ?_, card_biUnion ?_⟩
  · intro S hS
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hS
    exact (bin_cycle (hz i hi)).1
  · intro S hS T hT hne
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hS
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hT
    apply disjoint_left.mpr
    intro e hs ht
    have he := bin_of_shared_arc (hz i hi) (hz j hj) hs ht
    subst j
    exact disjoint_left.mp (hd i hi hj hne) hs ht
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro S hi hj
    obtain ⟨e, he⟩ := (bin_cycle (hz i hi)).2.1
    exact hij (bin_of_shared_arc (hz i hi) (hz j hj) he he)

end BipartiteFeedback
