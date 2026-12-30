module

public import Spanning.Blocks

@[expose] public section
namespace Spanning
open Classical

/-- Internal arcs of A contribute exactly one per unordered pair. Every
remaining arc into A from R has its tail in C, since A dominates Y. -/
theorem block_a {n k : Nat} {T : Digraph n} {X Y R A C : List (Fin n)}
    (t : Tournament T) (b : Bad k T X Y) (nr : R.Nodup) (na : A.Nodup)
    (ma : ∀ i, i ∈ A ↔ i ∈ R ∧ i ∈ X)
    (mc : ∀ i, i ∈ C ↔ i ∈ R ∧ i ∉ X ∧ i ∉ Y) :
    2*(A.map (entries T R)).sum + A.length ≤ A.length*A.length + 2*(C.length*A.length) := by
  have row (i) (hi : i ∈ A) : entries T R i ≤ entries T A i + C.length := by
    unfold entries
    rw [← List.length_append]
    apply List.Nodup.length_le_of_subset (nr.filter _)
    intro j hj
    obtain ⟨jr,e⟩ := List.mem_filter.mp hj
    apply List.mem_append.mpr
    by_cases jx : j ∈ X
    · exact .inl (List.mem_filter.mpr ⟨(ma j).mpr ⟨jr,jx⟩,e⟩)
    · exact .inr ((mc j).mpr ⟨jr,jx,fun jy =>
        t.2 i j (b.cross i ((ma i).mp hi).2 j jy) (of_decide_eq_true e)⟩)
  have sum (P : List (Fin n)) (sub : P ⊆ A) :
      (P.map (entries T R)).sum ≤ (P.map (entries T A)).sum + C.length * P.length := by
    induction P with
    | nil => simp
    | cons i l ih =>
      have := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      have := row i (sub (by simp))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  have := sum A (fun _ h => h)
  have := internal_count t na
  omega

end Spanning
