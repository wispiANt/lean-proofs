module

public import Spanning.Blocks

@[expose] public section
namespace Spanning
open Classical

/-- A low vertex of A receives at most one entry from X, no entry from
Y and at most one entry per member of C. Charge these savings on L. -/
theorem eight_a {n : Nat} {T : Digraph n} {X Y R A C L : List (Fin n)}
    (t : Tournament T) (b : Bad 8 T X Y) (nr : R.Nodup) (_na : A.Nodup)
    (nl : L.Nodup) (la : L ⊆ A) (ma : ∀ i, i ∈ A ↔ i ∈ R ∧ i ∈ X)
    (mc : ∀ i, i ∈ C ↔ i ∈ R ∧ i ∉ X ∧ i ∉ Y)
    (low : ∀ i ∈ L, entries T X i = 1) (cap : ∀ i ∈ R, indeg T i ≤ 9) :
    (A.map (entries T R)).sum + (8-C.length)*L.length ≤ 9*A.length := by
  have bound (i) (ia : i ∈ A) : entries T R i ≤ 9 := by
    have h := cap i ((ma i).mp ia).1
    rw [indeg_eq_filter] at h
    refine Nat.le_trans ?_ h
    unfold entries
    apply List.Nodup.length_le_of_subset (nr.filter _)
    intro j hj
    exact List.mem_filter.mpr ⟨List.mem_finRange j,(List.mem_filter.mp hj).2⟩
  have better (i) (il : i ∈ L) : entries T R i + (8-C.length) ≤ 9 := by
    have ix := ((ma i).mp (la il)).2
    have count : entries T R i ≤ entries T X i + C.length := by
      unfold entries
      rw [← List.length_append]
      apply List.Nodup.length_le_of_subset (nr.filter _)
      intro j hj
      obtain ⟨jr,arc⟩ := List.mem_filter.mp hj
      apply List.mem_append.mpr
      by_cases jx : j ∈ X
      · exact .inl (List.mem_filter.mpr ⟨jx,arc⟩)
      · exact .inr ((mc j).mpr ⟨jr,jx,fun jy =>
          t.2 i j (b.cross i ix j jy) (of_decide_eq_true arc)⟩)
    have := low i il
    have := bound i (la il)
    omega
  have sum (P : List (Fin n)) (sub : P ⊆ A) :
      (P.map (entries T R)).sum + (8-C.length)*(P.filter fun i => decide (i ∈ L)).length ≤
        9*P.length := by
    induction P with
    | nil => simp
    | cons i p ih =>
      have := ih (fun _ h => sub (List.mem_cons.mpr (.inr h)))
      by_cases il : i ∈ L
      · have := better i il
        simp only [List.length_cons,List.map_cons,List.sum_cons,List.filter_cons,il,
          decide_true,ite_true,Nat.mul_succ]
        omega
      · have := bound i (sub (by simp))
        simp only [List.length_cons,List.map_cons,List.sum_cons,List.filter_cons,il,
          decide_false,Bool.false_eq_true,ite_false,Nat.mul_succ]
        omega
  have le : L.length ≤ (A.filter fun i => decide (i ∈ L)).length :=
    nl.length_le_of_subset fun _ h => List.mem_filter.mpr ⟨la h,decide_eq_true h⟩
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _) (sum A (fun _ h => h))

end Spanning
