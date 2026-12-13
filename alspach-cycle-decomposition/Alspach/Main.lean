module

public import Alspach.General
public import Alspach.NEC

@[expose] public section

/-!
# Alspach's cycle decomposition problem (Bryant, Horsley and Pettersson, 2014)

D. Bryant, D. Horsley, W. Pettersson, "Cycle decompositions V: Complete graphs into cycles of
arbitrary lengths", Proc. London Math. Soc. 108 (2014), arXiv:1204.3709, Theorem 1.

A cycle is a list of distinct vertices of length at least 3; its edges join consecutive
vertices and the last vertex to the first. A cycle decomposition of `G` is a list of cycles,
each using only edges of `G`, such that every edge of `G` occurs exactly once among all their
edges (so the cycles are pairwise edge-disjoint and cover `G`).
-/

namespace Alspach.Main

open SimpleGraph

private theorem matching_subgraph {n : ℕ} {F : Finset (Sym2 (Fin n))}
    (hF : IsOneFactor F) :
    ∃ I : (completeGraph (Fin n)).Subgraph,
      I.IsPerfectMatching ∧ I.spanningCoe.edgeSet = (↑F : Set (Sym2 (Fin n))) := by
  classical
  let I : (completeGraph (Fin n)).Subgraph :=
    { verts := Set.univ
      Adj := fun v w => s(v, w) ∈ F
      adj_sub := fun h => (SimpleGraph.mem_edgeSet _).1
        (SimpleGraph.mem_edgeFinset.1 (by rw [edgeFinset_completeGraph]; exact mem_completeEdges.2 (hF.1 _ h)))
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩ }
  refine ⟨I, SimpleGraph.Subgraph.isPerfectMatching_iff.2 (fun v => ?_), ?_⟩
  · obtain ⟨e, ⟨heF, hve⟩, hu⟩ := hF.2 v
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hve
    exact ⟨w, heF, fun w' hw' =>
      Sym2.congr_right.1 (hu s(v, w') ⟨hw', Sym2.mem_mk_left _ _⟩)⟩
  · ext e
    induction e using Sym2.inductionOn with
    | _ v w =>
      rw [SimpleGraph.mem_edgeSet]
      simp [I, SimpleGraph.Subgraph.spanningCoe]

/-- Alspach's problem, odd order: `K_n` (n odd) has a decomposition into cycles of lengths
`m_1, ..., m_t` if and only if `3 ≤ m_i ≤ n` for all `i` and `m_1 + ... + m_t = n(n-1)/2`. -/
theorem alspach_odd (n : ℕ) (hn : Odd n) (ms : List ℕ) :
    (∃ cs : List (List (Fin n)),
        IsCycleDecomp (completeGraph (Fin n)) cs ∧ cs.map List.length = ms) ↔
      ((∀ m ∈ ms, 3 ≤ m ∧ m ≤ n) ∧ ms.sum = n * (n - 1) / 2) := by
  constructor
  · rintro ⟨cs, hc, rfl⟩
    exact (necessity_odd (by obtain ⟨k, hk⟩ := hn; omega) hc).2
  · rintro ⟨hb, hs⟩
    have hd : 2 ∣ n - 1 := by
      obtain ⟨k, hk⟩ := hn
      exact Nat.dvd_of_mod_eq_zero (by omega)
    rw [Nat.mul_div_assoc n hd] at hs
    obtain ⟨cs, hc, hl⟩ := (thm1 n ms ⟨hb, hs⟩).odd (by simpa using hn)
    exact ⟨cs, (isCycleDecomp_complete_iff cs).2 hc, hl⟩

/-! ## Even order -/

/-- Alspach's problem, even order: `K_n` (n even) has a decomposition into a perfect matching
and cycles of lengths `m_1, ..., m_t` if and only if `3 ≤ m_i ≤ n` for all `i` and
`m_1 + ... + m_t = n(n-2)/2`. -/
theorem alspach_even (n : ℕ) (hn : Even n) (ms : List ℕ) :
    (∃ (I : (completeGraph (Fin n)).Subgraph) (_ : I.IsPerfectMatching)
        (cs : List (List (Fin n))),
        IsCycleDecomp (completeGraph (Fin n) \ I.spanningCoe) cs ∧ cs.map List.length = ms) ↔
      ((∀ m ∈ ms, 3 ≤ m ∧ m ≤ n) ∧ ms.sum = n * (n - 2) / 2) := by
  classical
  constructor
  · rintro ⟨I, hI, cs, hc, rfl⟩
    exact (necessity_even hI hc).2
  · rintro ⟨hb, hs⟩
    have hd : 2 ∣ n - 2 := by
      obtain ⟨k, hk⟩ := hn
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have he : (n - 2) / 2 = (n - 1) / 2 := by
      obtain ⟨k, hk⟩ := hn
      omega
    rw [Nat.mul_div_assoc n hd, he] at hs
    obtain ⟨F, cs, hF, hc, hl⟩ := (thm1 n ms ⟨hb, hs⟩).even (by simpa using hn)
    obtain ⟨I, hI, heq⟩ := matching_subgraph hF
    letI : DecidableRel I.spanningCoe.Adj := Classical.decRel _
    have hEdges : I.spanningCoe.edgeFinset = F := by
      ext e
      rw [SimpleGraph.mem_edgeFinset, heq] <;> rfl
    refine ⟨I, hI, cs, (isCycleDecomp_iff_isDecomp _ cs).2 ?_, hl⟩
    rwa [SimpleGraph.edgeFinset_sdiff, edgeFinset_completeGraph, hEdges]


end Alspach.Main
