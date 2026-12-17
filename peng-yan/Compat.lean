module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

public section

namespace SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {u v w : V}

namespace Walk
theorem IsPath.eq_snd_or_eq_penultimate_of_start_mem_edges {p : G.Walk u u}
    (hp : p.dropLast.IsPath) (he : s(u,w) ∈ p.edges) : w = p.snd ∨ w = p.penultimate := by
  have hn : ¬ p.Nil := fun h => by simp [h.eq_nil] at he
  rw [← p.concat_dropLast (p.adj_penultimate hn), edges_concat,
    List.concat_eq_append,List.mem_append,List.mem_singleton] at he
  rcases he with he | he
  · left
    have h := hp.eq_snd_of_mem_edges he
    cases p with
    | nil => simp at he
    | cons a q =>
      cases q with
      | nil => simp at he
      | cons b r => simpa [dropLast_cons_cons, snd] using h
  · right
    rcases Sym2.eq_iff.mp he with h | h <;> grind

variable [DecidableEq V] [Fintype V]
omit [Fintype V] in
theorem IsHamiltonian.copy {p : G.Walk u v} (hp : p.IsHamiltonian) {a b : V}
    (e : u = a) (f : v = b) : (p.copy e f).IsHamiltonian := by subst a b; exact hp

theorem IsHamiltonian.reverse {p : G.Walk u v} (hp : p.IsHamiltonian) :
    p.reverse.IsHamiltonian := by
  rw [isHamiltonian_iff_isPath_and_length_eq]
  exact ⟨hp.isPath.reverse,by rw [length_reverse,hp.length_eq]⟩

theorem IsHamiltonianCycle.isHamiltonian_dropLast {p : G.Walk u u} (hp : p.IsHamiltonianCycle) :
    p.dropLast.IsHamiltonian := by
  rw [isHamiltonian_iff_isPath_and_length_eq]
  exact ⟨hp.isCycle.isPath_dropLast,by rw [length_dropLast,hp.length_eq]⟩

theorem IsHamiltonianCycle.isHamiltonian {p : G.Walk u u} (hp : p.IsHamiltonianCycle) :
    G.IsHamiltonian := fun _ => ⟨_,p,hp⟩

theorem closeHamiltonian {p : G.Walk u v} (hp : p.IsHamiltonian)
    (hn : 3 ≤ Fintype.card V) (h : G.Adj v u) : (p.cons h).IsHamiltonianCycle := by
  rw [isHamiltonianCycle_iff_isCycle_and_length_eq,cons_isCycle_iff,length_cons]
  have := hp.length_eq
  refine ⟨⟨hp.isPath,?_⟩,by omega⟩
  rw [Sym2.eq_swap]
  intro he
  have := hp.isPath.length_eq_one_of_mem_edges he
  omega
end Walk

theorem isHamiltonian_top [Fintype V] [DecidableEq V] (hn : 3 ≤ Fintype.card V) :
    (completeGraph V).IsHamiltonian := by
  classical
  let l := (Finset.univ : Finset V).toList
  have hne : l ≠ [] := by
    have hl : l.length = Fintype.card V := by simp [l]
    intro e; rw [e,List.length_nil] at hl; omega
  have nd : l.Nodup := Finset.nodup_toList _
  have ch : l.IsChain (completeGraph V).Adj := List.Pairwise.isChain nd
  let p := Walk.ofSupport l hne ch
  have hp : p.IsHamiltonian := by
    apply Walk.IsPath.isHamiltonian_of_mem
    · rw [Walk.isPath_def,Walk.support_ofSupport]; exact nd
    · intro x; rw [Walk.support_ofSupport]; simp [l]
  apply Walk.IsHamiltonianCycle.isHamiltonian (p := p.cons (by
    change l.getLast hne ≠ l.head hne
    intro h
    have := (hp.isPath.nil_iff_eq.mpr h.symm).length_eq_zero
    have := hp.length_eq
    omega))
  exact Walk.closeHamiltonian hp hn _

/-- Sum the tree edge count over the components using the degree sum. -/
theorem IsAcyclic.ncard_edgeSet_add_card_connectedComponent [Finite V] (h : G.IsAcyclic) :
    G.edgeSet.ncard + Nat.card G.ConnectedComponent = Nat.card V := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite G.ConnectedComponent
  have localSum (c : G.ConnectedComponent) :
      (∑ v : {x // G.connectedComponentMk x = c}, G.degree v.val) + 2 =
        ∑ _v : {x // G.connectedComponentMk x = c}, (2 : ℕ) := by
    let S := {x | G.connectedComponentMk x = c}
    have ht : (G.induce S).IsTree := ⟨c.connected_toSimpleGraph,h.induce S⟩
    have eq : ∀ v : S, (G.induce S).degree v = G.degree v.val :=
      fun v => degree_induce_of_neighborSet_subset
        (fun _ hy => c.mem_supp_of_adj_mem_supp v.property hy)
    have hs := (G.induce S).sum_degrees_eq_twice_card_edges
    simp_rw [eq] at hs
    change (∑ v : S, G.degree v.val) + 2 = ∑ _v : S, (2 : ℕ)
    rw [hs,Finset.sum_const,Finset.card_univ,smul_eq_mul]
    have := ht.card_edgeFinset
    omega
  have hs := Finset.sum_congr (rfl : (Finset.univ : Finset G.ConnectedComponent) = Finset.univ)
    (fun c _ => localSum c)
  erw [Finset.sum_add_distrib,Fintype.sum_fiberwise G.connectedComponentMk (fun x => G.degree x),Fintype.sum_fiberwise G.connectedComponentMk (fun _ => (2 : ℕ)),
    G.sum_degrees_eq_twice_card_edges,edgeFinset_card] at hs
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at hs
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  omega

end SimpleGraph
