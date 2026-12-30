module

public import Spanning.ShortMatching

@[expose] public section
namespace Spanning.Euler
open Classical
variable {n k d : Nat} {D E A : Digraph n}
private theorem distinct_on {α β : Type} {f : α → β} {M : List α} (nd : (M.map f).Nodup)
    {a b : α} (ha : a ∈ M) (hb : b ∈ M) (eq : f a = f b) : a = b := by
  induction M with
  | nil => simp at ha
  | cons i l ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp ha with rfl|rest <;> rcases List.mem_cons.mp hb with e|hb
    · exact e.symm
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨b,hb,eq.symm⟩))
    · subst i
      exact False.elim (nd.1 (List.mem_map.mpr ⟨a,rest,eq⟩))
    exact ih nd.2 rest hb

private theorem incoming_one (G : Digraph n) (i)
    (unique : ∀ a b, G a i → G b i → a = b) : indeg G i ≤ 1 := by
  rw [indeg_eq_filter]
  let Q := (List.finRange n).filter fun j => decide (G j i)
  have nd : Q.Nodup := (List.nodup_finRange n).filter _
  have hit (j) (hj : j ∈ Q) : G j i := of_decide_eq_true (List.mem_filter.mp hj).2
  by_cases pos : 0 < Q.length
  · obtain ⟨a,ha⟩ := List.exists_mem_of_length_pos pos
    exact nd.length_le_of_subset (l₂ := [a])
      (fun j hj => List.mem_singleton.mpr (unique j a (hit j hj) (hit a ha)))
  change Q.length ≤ 1
  omega

private theorem incoming_pos {G : Digraph n} {a i} (e : G a i) : 0 < indeg G i := by
  rw [indeg_eq_filter]
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange a,decide_eq_true e⟩)

private theorem fix_semicomplete (sc : Semicomplete E)
    (arcs : ∀ i j, A i j → (E i j ∧ E j i) ∧ ¬ A j i) : Semicomplete (fixArcs E A) := by
  refine ⟨fun i e => sc.1 i e.1,?_⟩
  intro i j ne
  by_cases a : A i j
  · exact .inl ⟨(arcs i j a).1.1,(arcs i j a).2⟩
  by_cases b : A j i
  · exact .inr ⟨(arcs j i b).1.1,(arcs j i b).2⟩
  exact (sc.2 i j ne).imp (fun e => ⟨e,b⟩) (fun e => ⟨e,a⟩)

private theorem full {L : List (Fin n)} (nd : L.Nodup) (len : L.length = n)
    (i : Fin n) : i ∈ L := by
  apply Classical.byContradiction
  intro bad
  have le := (List.nodup_cons.mpr ⟨bad,nd⟩).length_le_of_subset (l₂ := List.finRange n)
    (fun j _ => List.mem_finRange j)
  rw [List.length_cons,List.length_finRange,len] at le
  omega

private theorem corrected (hk : 1 ≤ k) (sc : Semicomplete D) (h : Strong D (2*k-1))
    (arc : ∀ i j, A i j → (D i j ∧ D j i) ∧ ¬ A j i)
    (out : ∀ i j, A i j → 2*k < weight D i) (cap : ∀ i, indeg (rev A) i ≤ 1)
    (give : ∀ i, weight D i < 2*k → ∃ j, A j i) (i) :
    2*k-2 ≤ indeg (fixArcs D A) i ∧ 2*k ≤ weight (fixArcs D A) i := by
  obtain ⟨a,b⟩ := fix_degrees arc i
  have lo := strong_indeg h sc.1 i
  have lim := cap i
  refine ⟨by omega,?_⟩
  unfold weight
  by_cases high : 2*k < weight D i
  · unfold weight at high; omega
  have zero : indeg (rev A) i = 0 := by
    rw [indeg_eq_filter,List.filter_eq_nil_iff.mpr]
    · rfl
    intro j _ e
    exact high (out i j (of_decide_eq_true e))
  by_cases low : weight D i < 2*k
  · obtain ⟨j,e⟩ := give i low
    have := incoming_pos e
    omega
  unfold weight at low
  omega

/-- Correct both indegree and outdegree weights at once. Each vertex
loses at most one possible arc in each direction. -/
theorem short_correction (hk : 1 ≤ k) (hd : 3 ≤ d) (small : 2*d < k)
    (hn : n = 2*k+d) (sc : Semicomplete D) (h : Strong D (2*k-1)) :
    ∃ E : Digraph n, Semicomplete E ∧ Subgraph E D ∧
      (∀ i, 2*k-2 ≤ indeg E i ∧ 2*k ≤ weight E i) ∧
      (∀ i, 2*k-2 ≤ indeg (rev E) i ∧ 2*k ≤ weight (rev E) i) := by
  obtain ⟨M,len,nl,nr,edge⟩ := short_matching hk hd small hn sc h
  let A : Digraph n := fun i j => (i,j) ∈ M ∧ (weight (rev D) i < 2*k ∨ weight D j < 2*k)
  have give (i j) (e : A i j) := edge i j e.1 e.2
  have arc (i j) (e : A i j) : (D i j ∧ D j i) ∧ ¬ A j i := by
    obtain ⟨lo,hi,a,b⟩ := give i j e
    refine ⟨⟨a,b⟩,fun r => ?_⟩
    rcases r.2 with l|l <;> omega
  refine ⟨fixArcs D A,fix_semicomplete sc arc,fun _ _ e => e.1,?_,?_⟩
  · apply corrected hk sc h arc (fun i j e => (give i j e).1)
    · intro i
      apply incoming_one
      intro a b ha hb
      exact congrArg Prod.snd (distinct_on nl ha.1 hb.1 rfl)
    intro i low
    obtain ⟨⟨j,l⟩,e,rfl⟩ := List.mem_map.mp (full nr (by rw [List.length_map,len]) i)
    exact ⟨j,e,.inr low⟩
  apply corrected (A := rev A) hk (rev_sc sc) (rev_strong h)
    (fun i j e => arc j i e) (fun i j e => (give j i e).2.1)
  · intro i
    apply incoming_one
    intro a b ha hb
    exact congrArg Prod.fst (distinct_on nr ha.1 hb.1 rfl)
  intro i low
  obtain ⟨⟨j,l⟩,e,rfl⟩ := List.mem_map.mp (full nl (by rw [List.length_map,len]) i)
  exact ⟨l,e,.inl low⟩

end Spanning.Euler
