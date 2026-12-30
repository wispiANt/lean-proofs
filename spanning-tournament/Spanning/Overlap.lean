module

public import Spanning.Blocks

@[expose] public section
namespace Spanning
open Classical
variable {n k a : Nat} {T : Digraph n} {X Y U V : List (Fin n)}

/-- If an old and new source side share a small nonempty set, that set
dominates the union of the opposite sides in the original tournament. -/
theorem overlap (b : Bad k T X Y) (f : Floor k a T) (nv : V.Nodup)
    (small : 0 < (X.filter (fun i => decide (i ∈ U))).length ∧
      (X.filter (fun i => decide (i ∈ U))).length < a)
    (cross : ∀ u ∈ X, u ∈ U → ∀ v ∈ V, T u v) :
    (X.filter (fun i => decide (i ∈ U))).length + Y.length + V.length + k ≤
      n + (Y.filter (fun i => decide (i ∈ V))).length := by
  let A := X.filter (fun i => decide (i ∈ U))
  let W := Y.filter (fun i => decide (i ∉ V))
  have nd : (W ++ V).Nodup := by
    refine List.nodup_append.mpr ⟨b.ny.filter _,nv,?_⟩
    intro i hi j hj eq
    subst j
    exact of_decide_eq_true (List.mem_filter.mp hi).2 hj
  have part (L : List (Fin n)) :
      (L.filter (fun i => decide (i ∉ V))).length +
      (L.filter (fun i => decide (i ∈ V))).length = L.length := by
    induction L with
    | nil => rfl
    | cons i l ih => by_cases h : i ∈ V <;> simp [h] at * <;> omega
  have p := part Y
  have len := b.ly
  change W.length + _ = _ at p
  have pos : 0 < (W ++ V).length := by
    rw [List.length_append]
    have h : (Y.filter (fun i => decide (i ∈ V))).length ≤ V.length :=
      List.Nodup.length_le_of_subset (b.ny.filter _) (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2)
    omega
  have bound : A.length + (W ++ V).length + k ≤ n := by
    apply Nat.le_of_not_lt
    intro size
    refine Nat.not_le_of_lt small.2 (f A (W ++ V) ⟨b.nx.filter _,nd,small.1,pos,size,?_⟩).1
    intro u hu v hv
    obtain ⟨xu,uu⟩ := List.mem_filter.mp hu
    rcases List.mem_append.mp hv with w|z
    · exact b.cross u xu v (List.mem_filter.mp w).1
    exact cross u xu (of_decide_eq_true uu) v z
  rw [List.length_append] at bound
  unfold A at bound
  omega

end Spanning
