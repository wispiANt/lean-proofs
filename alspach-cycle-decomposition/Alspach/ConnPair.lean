module

public import Alspach.AsymPath

@[expose] public section

/-!
# Connected cycle pairs (Asym Lemmas 2.4-2.7 outputs)

Asym 2.4-2.7 promise that the two cycles of the new leave form its only nontrivial component,
i.e. they share a vertex. `IsCyclePair` (Chain.lean) only records edge-disjointness and the
union; `IsConnCyclePair` adds a shared vertex. Used by `AsymChainLocal`.
-/

namespace Alspach

section ConnPair

variable {V : Type*} [DecidableEq V]

/-- An edge-disjoint union of an `m`-cycle and an `m'`-cycle that share a vertex
(so the union is one connected component). -/
def IsConnCyclePair (L : Finset (Sym2 V)) (m m' : ℕ) : Prop :=
  ∃ c d : List V, IsCycleList c ∧ IsCycleList d ∧ c.length = m ∧ d.length = m' ∧
    Disjoint (cyc c) (cyc d) ∧ L = cyc c ∪ cyc d ∧ ∃ w, w ∈ c ∧ w ∈ d

theorem IsConnCyclePair.toCyclePair {L : Finset (Sym2 V)} {m m' : ℕ}
    (h : IsConnCyclePair L m m') : IsCyclePair L m m' := by
  obtain ⟨c, d, hc, hd, hcl, hdl, hcd, hL, -⟩ := h
  exact ⟨c, d, hc, hd, hcl, hdl, hcd, hL⟩

theorem IsConnCyclePair.swap {L : Finset (Sym2 V)} {m m' : ℕ}
    (h : IsConnCyclePair L m m') : IsConnCyclePair L m' m := by
  obtain ⟨c, d, hc, hd, hcl, hdl, hcd, hL, w, hwc, hwd⟩ := h
  exact ⟨d, c, hd, hc, hdl, hcl, hcd.symm, by rw [hL, Finset.union_comm], w, hwd, hwc⟩

/-- The shared vertex has degree 4. -/
theorem IsConnCyclePair.exists_deg_four {L : Finset (Sym2 V)} {m m' : ℕ}
    (h : IsConnCyclePair L m m') : ∃ w, deg L w = 4 := by
  obtain ⟨c, d, hc, hd, -, -, hcd, hL, w, hwc, hwd⟩ := h
  exact ⟨w, by rw [hL, deg_union hcd, deg_cyc hc, deg_cyc hd, if_pos hwc, if_pos hwd]⟩

/-- A cycle pair with a vertex of degree 4 is connected: that vertex lies on both cycles. -/
theorem IsCyclePair.toConn_of_deg_four {L : Finset (Sym2 V)} {m m' : ℕ}
    (h : IsCyclePair L m m') {w : V} (hw : deg L w = 4) : IsConnCyclePair L m m' := by
  obtain ⟨c, d, hc, hd, hcl, hdl, hcd, hL⟩ := h
  refine ⟨c, d, hc, hd, hcl, hdl, hcd, hL, w, ?_⟩
  rw [hL, deg_union hcd, deg_cyc hc, deg_cyc hd] at hw
  by_cases h1 : w ∈ c
  · by_cases h2 : w ∈ d
    · exact ⟨h1, h2⟩
    · rw [if_pos h1, if_neg h2] at hw; omega
  · rw [if_neg h1] at hw; split_ifs at hw <;> omega

/-- A `(p, q)`-chain, as two cycles meeting in `c`, is a connected pair of a `p`-cycle and a
`q`-cycle. -/
theorem chain2_isConnCyclePair {L : Finset (Sym2 V)} {x y : List V} {c : V}
    (hnd : (x ++ c :: y).Nodup) (hx2 : 2 ≤ x.length) (hy2 : 2 ≤ y.length)
    (hL : L = cyc (x ++ [c]) ∪ cyc (c :: y)) :
    IsConnCyclePair L (x.length + 1) (y.length + 1) := by
  have hs := isChainSeq_chain2 hnd hx2 hy2
  have hn := hs.nodup_edgesOf
  have hc1 := hs.isCycle (x ++ [c]) (by simp [chain2])
  have hc2 := hs.isCycle (c :: y) (by simp [chain2])
  refine ⟨x ++ [c], c :: y, hc1, hc2, by simp, by simp, ?_, hL, c, by simp, by simp⟩
  rw [chain2, edgesOf_cons] at hn
  refine Finset.disjoint_left.2 fun e h1 h2 => ?_
  rw [edgesOf_cons] at hn
  exact List.disjoint_of_nodup_append hn (mem_cyc.1 h1) (List.mem_append_left _ (mem_cyc.1 h2))

theorem isConnCyclePair_of_chain {L : Finset (Sym2 V)} {p q : ℕ} (hC : IsChain L [p, q]) :
    IsConnCyclePair L p q := by
  obtain ⟨x, c, y, hx, hy, hx2, hy2, hnd, hL⟩ := isChain_two_iff.1 hC
  have h := chain2_isConnCyclePair hnd hx2 hy2 hL
  rwa [hx, hy] at h

end ConnPair

end Alspach
