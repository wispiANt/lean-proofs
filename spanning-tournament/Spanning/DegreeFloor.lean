module

public import Spanning.Blocks

@[expose] public section
namespace Spanning
open Classical
variable {n k l : Nat} {T : Digraph n} {X Y : List (Fin n)}

/-- Every member of X beats Y. The indegree bound limits its remaining
wins, whose sum over X is exactly the number of pairs in X. -/
private theorem left_floor (t : Tournament T) (d : ∀ x, k+l ≤ indeg T x)
    (b : Bad k T X Y) : 2*l+3 ≤ X.length := by
  have row (x) (hx : x ∈ X) : entries (rev T) X x + l + 2 ≤ X.length := by
    let P := X.filter fun z => decide (rev T z x)
    have nd : (P ++ Y).Nodup := by
      refine List.nodup_append.mpr ⟨b.nx.filter _,b.ny,?_⟩
      intro y hy z hz eq
      exact b.disjoint t y (List.mem_filter.mp hy).1 (eq.symm ▸ hz)
    have sub : P ++ Y ⊆ (List.finRange n).filter fun z => decide (rev T z x) := by
      intro y hy
      refine List.mem_filter.mpr ⟨List.mem_finRange y,?_⟩
      rcases List.mem_append.mp hy with p|q
      · exact (List.mem_filter.mp p).2
      · exact decide_eq_true (b.cross x hx y q)
    have le : entries (rev T) X x + Y.length ≤ indeg (rev T) x := by
      rw [indeg_eq_filter]
      have := nd.length_le_of_subset sub
      rw [List.length_append] at this
      exact this
    have := d x
    have := indeg_add_rev t x
    have := b.size
    have := b.lx
    have := x.isLt
    omega
  have sum (L : List (Fin n)) (sub : L ⊆ X) :
      (L.map (entries (rev T) X)).sum + (l+2)*L.length ≤ X.length*L.length := by
    induction L with
    | nil => simp
    | cons a L ih =>
      have := row a (sub (by simp))
      have := ih (fun _ h => sub (List.mem_cons.mpr (.inr h)))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  have le := sum X (fun _ h => h)
  rw [Nat.add_mul] at le
  have := internal_count (rev_tournament t) b.nx
  apply Nat.le_of_not_lt
  intro short
  have upper := Nat.mul_lt_mul_of_pos_right short b.lx
  rw [Nat.add_mul,Nat.mul_assoc] at upper
  omega

theorem floor_of_degree (t : Tournament T)
    (d : ∀ x, k+l ≤ indeg T x ∧ k+l ≤ indeg (rev T) x) : Floor k (2*l+3) T :=
  fun _ _ b => ⟨left_floor t (fun x => (d x).1) b,
    left_floor (rev_tournament t) (fun x => (d x).2) b.dual⟩

end Spanning
