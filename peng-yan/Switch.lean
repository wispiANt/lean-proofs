module

public import TauCeti.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Compat

public section

-- Adapted from Google DeepMind PaperLib/Combinatorics/SimpleGraph/Hamiltonian.lean
-- (Apache 2.0). Separate the host graph from the walk and retain edge information.
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Close a spanning path with two genuine edges, losing at most one path edge. -/
lemma closePath {G : SimpleGraph V} {u v : V}
    (hn : 3 ≤ Fintype.card V)
    (hdeg : Fintype.card V ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (p : (⊤ : SimpleGraph V).Walk u v) (hp : p.IsHamiltonian) :
    ∃ (c : (⊤ : SimpleGraph V).Walk u u), c.IsHamiltonianCycle ∧
      c.edgeSet ⊆ G.edgeSet ∪ p.edgeSet ∧
      ∃ e, p.edgeSet ⊆ insert e c.edgeSet := by
  classical
  have hpath : p.IsPath := hp.isPath
  have hlen : p.length = Fintype.card V - 1 := hp.length_eq
  let m := p.length
  have hm_eq : m = Fintype.card V - 1 := hlen
  let A : Finset (Fin m) := univ.filter fun i ↦ G.Adj u (p.getVert (i.val + 1))
  let B : Finset (Fin m) := univ.filter fun i ↦ G.Adj (p.getVert i.val) v
  have hcardA : (G.neighborSet u).ncard = #A := by
    rw [ncard_neighborSet, ← card_neighborFinset_eq_degree]; symm
    refine Finset.card_bij (fun i _ ↦ p.getVert (i.val + 1))
      (fun i hi ↦ by rw [mem_neighborFinset]; exact (mem_filter.mp hi).2)
      (fun i _ j _ hij ↦ ?_) fun w hw ↦ ?_
    · have h1 : i.val + 1 ∈ {k | k ≤ p.length} := by dsimp; omega
      have h2 : j.val + 1 ∈ {k | k ≤ p.length} := by dsimp; omega
      have heq := hpath.getVert_injOn h1 h2 hij; exact Fin.ext (by omega)
    · rw [mem_neighborFinset] at hw
      obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support w)
      have hk0 : k ≠ 0 := by rintro rfl; exact G.irrefl (Walk.getVert_zero p ▸ hw)
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      exact ⟨⟨k - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by simpa [Nat.sub_add_cancel hk1]⟩,
        by simp [Nat.sub_add_cancel hk1]⟩
  have hcardB : (G.neighborSet v).ncard = #B := by
    rw [ncard_neighborSet, ← card_neighborFinset_eq_degree]; symm
    refine Finset.card_bij (fun i _ ↦ p.getVert i.val)
      (fun i hi ↦ by rw [mem_neighborFinset]; exact ((mem_filter.mp hi).2).symm)
      (fun i _ j _ hij ↦ Fin.ext (hpath.getVert_injOn i.isLt.le j.isLt.le hij)) fun w hw ↦ ?_
    rw [mem_neighborFinset] at hw
    obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support w)
    have hk_lt : k < m := by
      rcases hk.eq_or_lt with rfl | hlt
      · rw [Walk.getVert_length] at hw; exact (G.irrefl hw).elim
      · exact hlt
    exact ⟨⟨k, hk_lt⟩, mem_filter.mpr ⟨mem_univ _, hw.symm⟩, rfl⟩
  have hinter_pos : 0 < #(A ∩ B) := by
    have hunion : #(A ∪ B) ≤ m := (card_le_univ (A ∪ B)).trans_eq (Fintype.card_fin m)
    have hsum := card_union_add_card_inter A B; omega
  obtain ⟨i, hiAB⟩ := Finset.card_pos.mp hinter_pos
  rw [mem_inter, mem_filter, mem_filter] at hiAB
  have hi_le : i.val ≤ p.length := i.isLt.le
  have hip1_le : i.val + 1 ≤ p.length := i.isLt
  have hdisj : (p.take i.val).support.Disjoint (p.drop (i.val + 1)).support := by
    have hnd := hpath.support_nodup
    rw [← List.take_append_drop (i.val + 1) p.support, List.nodup_append'] at hnd
    intro w hwP hwQ; rw [Walk.support_take] at hwP
    rw [Walk.drop_support_eq_support_drop_min, Nat.min_eq_left hip1_le] at hwQ
    exact hnd.2.2 hwP hwQ
  have hne_sym : s(u, p.getVert (i.val + 1)) ≠ s(v, p.getVert i.val) := fun hsym ↦ by
    rcases Sym2.eq_iff.mp hsym with ⟨huv_eq, _⟩ | ⟨hu_eq, hv_eq⟩
    · have hu0 : p.getVert 0 = p.getVert p.length := by simpa using huv_eq
      have := hpath.getVert_injOn (Nat.zero_le p.length) (Nat.le_refl p.length) hu0; omega
    · have := (hpath.getVert_eq_start_iff hi_le).mp hu_eq.symm
      have := (hpath.getVert_eq_end_iff hip1_le).mp hv_eq; omega
  have ha := (show G ≤ (⊤ : SimpleGraph V) from le_top) hiAB.1.2
  have hb := (show G ≤ (⊤ : SimpleGraph V) from le_top) hiAB.2.2.symm
  let cyc : (⊤ : SimpleGraph V).Walk u u := Walk.cons ha
    ((p.drop (i.val + 1)).append (Walk.cons hb (p.take i.val).reverse))
  have hcyc : cyc.IsCycle :=
    (hpath.take i.val).isCycle_cons_append_cons_reverse (hpath.drop (i.val + 1)) hdisj
      ha hb hne_sym
  have hcyc_len : cyc.length = Fintype.card V := by
    simp only [cyc, Walk.length_cons, Walk.length_append, Walk.length_reverse,
      Walk.take_length, Walk.drop_length]
    have : i.val ⊓ p.length = i.val := Nat.min_eq_left hi_le; omega
  refine ⟨cyc, Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hcyc,hcyc_len⟩, ?_, ?_⟩
  · intro e he
    change e ∈ cyc.edges at he
    simp only [cyc, Walk.edges_cons, Walk.edges_append, Walk.edges_drop, Walk.edges_reverse,
      Walk.edges_take, List.mem_cons, List.mem_append, List.mem_reverse] at he
    rcases he with rfl | h | rfl | h
    · exact Or.inl hiAB.1.2
    · exact Or.inr (List.mem_of_mem_drop h)
    · exact Or.inl hiAB.2.2.symm
    · exact Or.inr (List.mem_of_mem_take h)
  · have hi : i.val < p.edges.length := by simpa using hip1_le
    refine ⟨p.edges[i.val], ?_⟩
    intro e he
    change e ∈ p.edges at he
    have eq := List.take_append_drop i.val p.edges
    rw [List.drop_eq_getElem_cons hi] at eq
    rw [← eq, List.mem_append, List.mem_cons] at he
    change e = _ ∨ e ∈ cyc.edges
    simp only [cyc, Walk.edges_cons, Walk.edges_append, Walk.edges_drop, Walk.edges_reverse,
      Walk.edges_take, List.mem_cons, List.mem_append, List.mem_reverse]
    tauto

lemma cutGap {G : SimpleGraph V} {a u v : V} (c : G.Walk a a)
    (hc : c.IsHamiltonianCycle) (he : s(u,v) ∈ c.edges) :
    ∃ p : G.Walk u v, p.IsHamiltonian ∧ s(u,v) ∉ p.edgeSet ∧
      c.edgeSet = insert s(u,v) p.edgeSet := by
  have hv_mem : v ∈ c.support := hc.mem_support v
  let c' := c.rotate v hv_mem
  have hc' : c'.IsHamiltonianCycle := hc.rotate hv_mem
  have he' : s(v, u) ∈ c'.edges := by
    rw [Sym2.eq_swap]; exact (c.rotate_edges v hv_mem).mem_iff.mpr he
  rcases hc'.isCycle.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges he' with
    hsnd | hpen
  · have hnd := hc'.isCycle.edges_nodup
    rw [← c'.cons_tail_eq hc'.not_nil, Walk.edges_cons, List.nodup_cons] at hnd
    have hnotmem : s(u, v) ∉ c'.tail.edges :=
      (by rw [← hsnd, Sym2.eq_swap] : s(u, v) = s(v, c'.snd)) ▸ hnd.1
    let p₀ : G.Walk u v := c'.tail.copy hsnd.symm rfl
    refine ⟨p₀, hc'.isHamiltonian_tail.copy hsnd.symm rfl, by simpa [p₀] using hnotmem, ?_⟩
    ext e
    change e ∈ c.edges ↔ e = s(u,v) ∨ e ∈ p₀.edges
    rw [← (c.rotate_edges v hv_mem).mem_iff]
    change e ∈ c'.edges ↔ _
    conv_lhs => rw [← c'.cons_tail_eq hc'.not_nil, Walk.edges_cons, List.mem_cons, Sym2.eq_swap]
    subst u
    simp [p₀]
  · have hnd := hc'.isCycle.edges_nodup
    rw [← c'.concat_dropLast (c'.adj_penultimate hc'.not_nil), Walk.edges_concat,
      List.nodup_concat] at hnd
    have hnotmem : s(u, v) ∉ c'.dropLast.edges :=
      (by rw [← hpen] : s(u, v) = s(c'.penultimate, v)) ▸ hnd.1
    let p₀ : G.Walk u v := c'.dropLast.reverse.copy hpen.symm rfl
    refine ⟨p₀, hc'.isHamiltonian_dropLast.reverse.copy hpen.symm rfl,
      by simpa [p₀] using hnotmem, ?_⟩
    ext e
    change e ∈ c.edges ↔ e = s(u,v) ∨ e ∈ p₀.edges
    rw [← (c.rotate_edges v hv_mem).mem_iff]
    change e ∈ c'.edges ↔ _
    conv_lhs => rw [← c'.concat_dropLast (c'.adj_penultimate hc'.not_nil), Walk.edges_concat,
      List.concat_eq_append]
    subst u
    simp [p₀, or_comm]

/-- Remove gaps one at a time. Each step costs at most one edge of the protected set F. -/
lemma repair {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V) (hd : ∀ v, Fintype.card V ≤ 2 * G.degree v)
    (F : Set (Sym2 V)) (hf : F ⊆ G.edgeSet)
    {a : V} (c : (⊤ : SimpleGraph V).Walk a a) (hc : c.IsHamiltonianCycle) :
    ∃ (u : V) (w : G.Walk u u), w.IsHamiltonianCycle ∧
      (F \ w.edgeSet).ncard ≤ (F \ c.edgeSet).ncard + (c.edgeSet \ G.edgeSet).ncard := by
  by_cases h : c.edgeSet ⊆ G.edgeSet
  · have ht : ∀ e, e ∈ c.edges → e ∈ G.edgeSet := fun _ he => h he
    refine ⟨a,c.transfer G ht,hc.transfer ht,?_⟩
    rw [Walk.edgeSet_transfer]
    omega
  obtain ⟨e,he,heg⟩ := Set.not_subset.mp h
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨p,hp,hnot,eq⟩ := cutGap c hc he
    have hsum : Fintype.card V ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard := by
      rw [G.ncard_neighborSet,G.ncard_neighborSet]
      have := hd u
      have := hd v
      omega
    obtain ⟨q,hq,hsub,f,hf'⟩ := closePath hn hsum p hp
    have less : (q.edgeSet \ G.edgeSet).ncard < (c.edgeSet \ G.edgeSet).ncard := by
      apply Set.ncard_lt_ncard _ (Set.toFinite _)
      rw [eq]
      constructor
      · intro x hx
        exact ⟨Or.inr ((hsub hx.1).resolve_left hx.2),hx.2⟩
      · intro hh
        exact hnot ((hsub (hh ⟨Or.inl rfl, heg⟩).1).resolve_left heg)
    have loss : F \ q.edgeSet ⊆ insert f (F \ c.edgeSet) := by
      rw [eq]
      grind
    have bound := (Set.ncard_le_ncard loss (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
    obtain ⟨b,w,hw,hw'⟩ := repair hn hd F hf q hq
    exact ⟨b,w,hw,by omega⟩
termination_by (c.edgeSet \ G.edgeSet).ncard
