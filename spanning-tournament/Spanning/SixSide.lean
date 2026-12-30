module

public import Spanning.MiddleDegree
public import Spanning.SelectEdge
public import Spanning.DegreeFloor
public import Spanning.Survive
public import Spanning.Overlap

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {T D : Digraph n} {X Y U V : List (Fin n)}

theorem six_wins_bound (t : Tournament T) (nx : X.Nodup) (ny : Y.Nodup)
    (dis : ∀ i ∈ X, i ∉ Y) (x : Fin n) (win : ∀ i ∈ Y, T x i) :
    entries (rev T) X x + Y.length + indeg T x < n := by
  let P := X.filter fun z => decide (rev T z x)
  have nd : (P ++ Y).Nodup := List.nodup_append.mpr
    ⟨nx.filter _,ny,fun i hi j hj eq => dis i (List.mem_filter.mp hi).1 (eq.symm ▸ hj)⟩
  have sub : P ++ Y ⊆ (List.finRange n).filter fun z => decide (rev T z x) := by
    intro i hi
    refine List.mem_filter.mpr ⟨List.mem_finRange i,?_⟩
    rcases List.mem_append.mp hi with p|q
    · exact (List.mem_filter.mp p).2
    · exact decide_eq_true (win i q)
  have le : entries (rev T) X x + Y.length ≤ indeg (rev T) x := by
    rw [indeg_eq_filter]
    have := nd.length_le_of_subset sub
    rw [List.length_append] at this
    exact this
  have := indeg_add_rev t x
  have := x.isLt
  omega

/-- When no member of X has degree k, its average internal outdegree
of 5/2 forces at least three members to reach the maximum of three.
They have degree k+1 and lose to all separator vertices. -/
theorem six_side_structure (t : Tournament T) (b : Bad k T X Y) (eq : X.length = 6)
    (deg : ∀ i ∈ X, k < indeg T i) :
    (∀ i ∈ X, entries (rev T) X i ≤ 3) ∧
    ∃ G : List (Fin n), G.Nodup ∧ G ⊆ X ∧ G.length = 3 ∧
      ∀ i ∈ G, indeg T i = k+1 ∧ entries (rev T) X i = 3 ∧
        ∀ j, j ∉ X → j ∉ Y → T j i := by
  have size := b.size
  have bound (i) (hi : i ∈ X) := six_wins_bound t b.nx b.ny (b.disjoint t) i (b.cross i hi)
  have cap (i) (hi : i ∈ X) : entries (rev T) X i ≤ 3 := by
    have := bound i hi
    have := deg i hi
    omega
  let p (i) := decide (entries (rev T) X i = 3)
  have sum (L : List (Fin n)) (sub : L ⊆ X) :
      (L.map (entries (rev T) X)).sum ≤ 2*L.length + (L.filter p).length := by
    induction L with
    | nil => simp
    | cons i L ih =>
      have := cap i (sub (by simp))
      have := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      simp only [List.map_cons,List.sum_cons,List.length_cons,List.filter_cons]
      split <;> rename_i e <;> simp [p] at e <;> try rw [List.length_cons]
      all_goals omega
  have many : 3 ≤ (X.filter p).length := by
    have := sum X (fun _ h => h)
    have count := internal_count (rev_tournament t) b.nx
    rw [eq] at count
    omega
  refine ⟨cap,(X.filter p).take 3,(b.nx.filter _).take,?_,by simp [many],?_⟩
  · exact fun _ h => (List.mem_filter.mp (List.mem_of_mem_take h)).1
  intro i hi
  obtain ⟨ix,score⟩ := List.mem_filter.mp (List.mem_of_mem_take hi)
  have win : entries (rev T) X i = 3 := of_decide_eq_true score
  have := bound i ix
  have := deg i ix
  refine ⟨by omega,win,?_⟩
  intro j jx jy
  apply (t.1.2 j i (fun e => jx (e.symm ▸ ix))).resolve_right
  intro ij
  have := six_wins_bound t b.nx (List.nodup_cons.mpr ⟨jy,b.ny⟩)
    (fun a ha => by simp [b.disjoint t a ha, show a ≠ j from fun e => jx (e ▸ ha)]) i
    (fun a ha => (List.mem_cons.mp ha).elim (fun e => e.symm ▸ ij) (b.cross i ix a))
  rw [List.length_cons] at this
  omega

theorem six_side_order (hk : 13 ≤ k) (hn : 3*k+1 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (m : Minimum T D)
    (b : Bad k T X Y) (eq : X.length = 6) : 4*k ≤ n+8 ∧ 2*k-1 ≤ Y.length := by
  have size := b.size
  suffices 4*k ≤ n+8 by omega
  apply Nat.le_of_not_lt
  intro short
  have deg := extended_degree (k := k) (l := 2) (by omega) (by omega) (by omega) d h m
  have := (floor_of_degree m.1 deg _ _ b).1
  omega

end Spanning
