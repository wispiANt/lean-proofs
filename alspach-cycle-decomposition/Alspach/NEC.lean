module

public import Alspach.Bridge

@[expose] public section

namespace Alspach

open SimpleGraph

/-- Each vertex on a simple cycle is incident to precisely its incoming and outgoing edges. -/
private theorem cycle_degree_even {V : Type*} [DecidableEq V] {c : List V}
    (hc : IsCycleList c) (v : V) : Even (deg (cycleEdges c).toFinset v) := by
  classical
  obtain ⟨hnd, h3⟩ := isCycleList_iff.1 hc
  by_cases hv : v ∈ c
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
    let j := if i = 0 then c.length - 1 else i - 1
    have hj : j < c.length := by dsimp [j]; split_ifs <;> omega
    have hji : (j + 1) % c.length = i := by
      rw [succ_mod_eq hj]
      dsimp [j]
      split_ifs <;> omega
    have hne : i ≠ j := by dsimp [j]; split_ifs <;> omega
    let E := cycleEdges c
    have hi' : i < E.length := by simpa [E] using hi
    have hj' : j < E.length := by simpa [E] using hj
    have hpair : E.toFinset.filter (fun e => getElem c i hi ∈ e) = {E[i], E[j]} := by
      ext e
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨he, hv⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
        have hk' : k < c.length := by simpa [E] using hk
        change getElem c i hi ∈ (cycleEdges c)[k] at hv
        rw [getElem_cycleEdges] at hv
        rcases Sym2.mem_iff.1 hv with h | h
        · left
          have : i = k := nodup_getElem_inj hnd hi hk' h
          subst k
          rfl
        · right
          have hidx : i = (k + 1) % c.length := nodup_getElem_inj hnd hi _ h
          have : k = j := by
            rw [succ_mod_eq hk'] at hidx
            rw [succ_mod_eq hj] at hji
            split_ifs at hidx hji <;> omega
          subst k
          rfl
      · rintro (rfl | rfl)
        · refine ⟨List.getElem_mem _, ?_⟩
          change getElem c i hi ∈ (cycleEdges c)[i]
          rw [getElem_cycleEdges]
          exact Sym2.mem_iff.2 (Or.inl rfl)
        · refine ⟨List.getElem_mem _, ?_⟩
          change getElem c i hi ∈ (cycleEdges c)[j]
          rw [getElem_cycleEdges]
          exact Sym2.mem_iff.2 (Or.inr (by congr 1; exact hji.symm))
    have hde : E[i] ≠ E[j] := fun h => hne (nodup_getElem_inj (nodup_cycleEdges hc) hi' hj' h)
    change Even (E.toFinset.filter (fun e => getElem c i hi ∈ e)).card
    rw [hpair, Finset.card_pair hde]
    decide
  · have hzero : (cycleEdges c).toFinset.filter (fun e => v ∈ e) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro e he
      obtain ⟨he, hv'⟩ := Finset.mem_filter.1 he
      exact hv (mem_of_mem_cycleEdges (List.mem_toFinset.1 he) hv')
    unfold deg
    rw [hzero, Finset.card_empty]
    decide

private theorem packing_degree_even {V : Type*} [DecidableEq V] (cs : List (List V))
    (hc : ∀ c ∈ cs, IsCycleList c) (hd : (edgesOf cs).Nodup) (v : V) :
    Even (deg (edgesOf cs).toFinset v) := by
  induction cs with
  | nil => simp [deg]
  | cons c cs ih =>
    rw [edgesOf_cons, List.nodup_append] at hd
    have hdis : Disjoint (cycleEdges c).toFinset (edgesOf cs).toFinset := by
      rw [Finset.disjoint_left]
      intro e he he'
      exact hd.2.2 e (List.mem_toFinset.1 he) e (List.mem_toFinset.1 he') rfl
    rw [edgesOf_cons, List.toFinset_append, deg_union hdis]
    exact (cycle_degree_even (hc c (by simp)) v).add
      (ih (fun c' hc' => hc c' (List.mem_cons_of_mem _ hc')) hd.2.1)

/-- V, Theorem 1 (necessity, without a perfect matching), for positive order.
The empty graph is the degenerate exception to oddness. -/
theorem necessity_odd {n : ℕ} (hn : 0 < n) {cs : List (List (Fin n))}
    (h : IsCycleDecomp (completeGraph (Fin n)) cs) :
    Odd n ∧ (∀ m ∈ cs.map List.length, 3 ≤ m ∧ m ≤ n) ∧
    (cs.map List.length).sum = n * (n - 1) / 2 := by
  refine ⟨?_, h.lengths_complete⟩
  have hp := (isCycleDecomp_complete_iff cs).1 h
  have hEq : (edgesOf cs).toFinset = completeEdges (Fin n) := by
    ext e
    exact List.mem_toFinset.trans ⟨hp.subset e, hp.cover e⟩
  let v : Fin n := ⟨0, hn⟩
  have he := packing_degree_even cs hp.isCycle hp.nodup v
  rw [hEq, ← edgeFinset_completeGraph] at he
  have hn' : deg (completeGraph (Fin n)).edgeFinset v = n - 1 := by
    unfold deg
    rw [← SimpleGraph.incidenceFinset_eq_filter, SimpleGraph.card_incidenceFinset_eq_degree]
    simp
  rw [hn'] at he
  obtain ⟨k, hk⟩ := he
  exact ⟨k, by omega⟩

/-- V, Theorem 1 (necessity, with a perfect matching): the cycles decompose `K_n - I`. -/
theorem necessity_even {n : ℕ} {cs : List (List (Fin n))}
    {I : (completeGraph (Fin n)).Subgraph} (hI : I.IsPerfectMatching)
    (h : IsCycleDecomp (completeGraph (Fin n) \ I.spanningCoe) cs) :
    Even n ∧ (∀ m ∈ cs.map List.length, 3 ≤ m ∧ m ≤ n) ∧
    (cs.map List.length).sum = n * (n - 2) / 2 := by
  classical
  letI : DecidableRel I.spanningCoe.Adj := Classical.decRel _
  letI : DecidableRel (completeGraph (Fin n) \ I.spanningCoe).Adj := Classical.decRel _
  have hp := (isCycleDecomp_iff_isDecomp _ cs).1 h
  rw [SimpleGraph.edgeFinset_sdiff, edgeFinset_completeGraph] at hp
  have he : Even n := by simpa using hI.even_card
  refine ⟨he, ?_, ?_⟩
  · intro m hm
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hm
    simpa using hp.toIsPacking.length_le hc
  · letI : ∀ v, Fintype (I.neighborSet v) := fun _ => Fintype.ofFinite _
    have hdeg := SimpleGraph.Subgraph.isPerfectMatching_iff_forall_degree.1 hI
    have hcard := I.spanningCoe.sum_degrees_eq_twice_card_edges
    have hnI : n = 2 * I.spanningCoe.edgeFinset.card := by
      simpa [SimpleGraph.Subgraph.degree_spanningCoe, hdeg] using hcard
    have hsub : I.spanningCoe.edgeFinset ⊆ completeEdges (Fin n) := by
      rw [← edgeFinset_completeGraph]
      exact SimpleGraph.edgeFinset_mono I.spanningCoe_le
    rw [hp.sum_length, Finset.card_sdiff_of_subset hsub, card_completeEdges,
      Fintype.card_fin, Nat.choose_two_right]
    by_cases hn : n = 0
    · subst n; simp
    · have hmul : n * (n - 1) = n * (n - 2) + n := by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, Nat.mul_add, Nat.mul_one]
      omega

end Alspach
