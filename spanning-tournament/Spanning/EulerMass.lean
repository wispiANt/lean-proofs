module

public import Spanning.EulerEvent

@[expose] public section
namespace Spanning.Euler
open Classical
variable {n k : Nat} {D : Digraph n} {X : List (Fin n)} {E I : TokenEdges n}

private theorem group_partition (X G : List (Fin n)) (nd : G.Nodup) (E : TokenEdges n) :
    (hitSizes (belongs X) G E).sum =
      ((ends E).filter fun x => decide (∃ j ∈ G, belongs X j x = true)).length := by
  induction G with
  | nil => simp [hitSizes]; rw [List.filter_eq_nil_iff.mpr (by simp)]; rfl
  | cons j G ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    unfold hitSizes at *
    rw [List.map_cons,List.sum_cons,ih tail]
    generalize ends E = A
    induction A with
    | nil => rfl
    | cons x A ih =>
      by_cases b : belongs X j x = true
      · have no : ¬ ∃ i ∈ G, belongs X i x = true := by
          rintro ⟨i,hi,c⟩
          have e : j = i := Option.some.inj
            ((of_decide_eq_true b).2.symm.trans (of_decide_eq_true c).2)
          exact out (e ▸ hi)
        simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left] at ih ⊢
        simp [b,no] at ih ⊢
        omega
      · simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left] at ih ⊢
        by_cases yes : ∃ i ∈ G, belongs X i x = true <;> simp [b,yes] at ih ⊢ <;> omega

theorem hitSizes_eq_free (D : Digraph n) (X : List (Fin n)) (E : TokenEdges n) :
    (hitSizes (belongs X) (groups D X) E).sum =
      ((ends E).filter fun x => decide (realFree D X x)).length :=
  by
    rw [group_partition X (groups D X) ((List.nodup_finRange _).filter _)]
    congr 1
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]; rfl

theorem group_size (X : List (Fin n)) (ne : (ends E).Nodup) (j : Fin n) :
    ((ends E).filter (belongs X j)).length ≤ X.length := by
  have sub : (ends E).filter (belongs X j) ⊆ X.map (fun i => (some i, some j)) := by
    intro x hx
    obtain ⟨a,b⟩ := of_decide_eq_true (List.mem_filter.mp hx).2
    obtain ⟨i,hi,c⟩ := List.mem_map.mp a
    exact List.mem_map.mpr ⟨i,hi,Prod.ext c b.symm⟩
  simpa using List.Nodup.length_le_of_subset (ne.filter _) sub

private theorem group_lower (nx : X.Nodup) (G : List (Fin n)) (A : Digraph n)
    (inc : ∀ j ∈ G, ∀ i ∈ X, A j i → (some i,some j) ∈ ends E) :
    (X.map (entries A G)).sum ≤ (hitSizes (belongs X) G E).sum := by
  rw [entries_swap]
  unfold hitSizes
  induction G with
  | nil => simp
  | cons j G ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    refine Nat.add_le_add ?_ (ih fun l hl => inc l (by simp [hl]))
    have sub : (X.filter fun i => decide (rev A i j)) ⊆
        ((ends E).filter (belongs X j)).map (fun x => x.1.getD j) := by
      intro i hi
      obtain ⟨ix,arc⟩ := List.mem_filter.mp hi
      exact List.mem_map.mpr ⟨(some i,some j),List.mem_filter.mpr
        ⟨inc j (by simp) i ix (of_decide_eq_true arc),by simp [belongs,ix]⟩,rfl⟩
    unfold entries
    simpa using List.Nodup.length_le_of_subset (nx.filter _) sub

private theorem row_identity (d : Semicomplete D) (nx : X.Nodup) (i : Fin n) :
    entries D X i + entries (rev D) X i + (if i ∈ X then 1 else 0) =
      X.length + entries (digons D) X i := by
  unfold entries rev digons
  induction X with
  | nil => simp
  | cons j X ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nx
    specialize ih tail
    by_cases eq : i = j
    · subst j
      simp [out,d.1] at ih ⊢
      omega
    have pair := d.2 i j eq
    by_cases a : D i j <;> by_cases b : D j i <;> simp [a,b,eq] at pair ih ⊢ <;> omega

private theorem internal_mass (d : Semicomplete D) (nx : X.Nodup)
    (inc : ∀ i j, (some i,some j) ∈ ends I ↔ i ∈ X ∧ j ∈ X ∧ digons D j i) :
    (X.map (entries D X)).sum ≤ X.length*(X.length-1) ∧
    2*(X.map (entries D X)).sum ≤ X.length*(X.length-1) + 2*I.length := by
  have aux (S : List (Fin n)) (sub : S ⊆ X) :
      (S.map (entries D X)).sum ≤ S.length*(X.length-1) ∧
      (S.map (entries D X)).sum + (S.map (entries (rev D) X)).sum =
        S.length*(X.length-1) + (S.map (entries (digons D) X)).sum := by
    induction S with
    | nil => simp
    | cons i S ih =>
      have ix := sub (List.mem_cons_self ..)
      specialize ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      have r := row_identity d nx i
      rw [ite_eq_left ix] at r
      have nd : (i :: (X.filter fun j => decide (D j i))).Nodup :=
        List.nodup_cons.mpr ⟨by simp [d.1],nx.filter _⟩
      have le : entries D X i + 1 ≤ X.length :=
        nd.length_le_of_subset (by intro j hj; rcases List.mem_cons.mp hj with rfl|hj
                                   · exact ix
                                   · exact (List.mem_filter.mp hj).1)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  obtain ⟨le,eq⟩ := aux X (fun _ h => h)
  have symm := entries_swap D X X
  have low := group_lower (E := I) nx X (digons D)
    (fun j jx i ix arc => (inc i j).mpr ⟨ix,jx,arc⟩)
  rw [group_partition X X nx] at low
  have upper := Nat.le_trans low (List.length_filter_le _ _)
  rw [ends_length] at upper
  exact ⟨le,by omega⟩

private theorem outer_rows (deg : ∀ i ∈ X, 2*k-2 ≤ indeg D i) :
    X.length * (2*k-2) ≤ (X.map (entries D X)).sum + X.length * (locked D X).length +
      (X.map (entries D (groups D X))).sum := by
  suffices aux : ∀ S : List (Fin n), S ⊆ X →
      S.length * (2*k-2) ≤ (S.map (entries D X)).sum + S.length * (locked D X).length +
        (S.map (entries D (groups D X))).sum from aux X (fun _ h => h)
  intro S sub
  induction S with
  | nil => simp
  | cons i S ih =>
    specialize ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    have di := deg i (sub (List.mem_cons_self ..))
    rw [indeg_eq_filter] at di
    let p := fun j => decide (D j i)
    have cover : (List.finRange n).filter p ⊆ X.filter p ++ locked D X ++ (groups D X).filter p := by
      intro j hj
      have arc := (List.mem_filter.mp hj).2
      by_cases inX : j ∈ X
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨inX,arc⟩))))
      by_cases perm : PermEntry D X j
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (by simp [locked,inX,perm]))))
      exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨by simp [groups,inX,perm],arc⟩))
    have le := Nat.le_trans di (List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _) cover)
    rw [List.length_append,List.length_append] at le
    change 2*k-2 ≤ entries D X i + (locked D X).length + entries D (groups D X) i at le
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    rw [Nat.succ_mul S.length,Nat.succ_mul S.length]
    omega

/-- Each missing internal digon saves an internal predecessor and thus
forces one additional free exterior endpoint. Only inclusion of the real
digons in the two edge lists is necessary. -/
theorem exterior_mass (d : Semicomplete D) (nx : X.Nodup)
    (deg : ∀ i ∈ X, 2*k-2 ≤ indeg D i) (small : X.length ≤ k)
    (few : (locked D X).length ≤ k-1)
    (ex : ∀ i j, (some i,some j) ∈ ends E ↔ i ∈ X ∧ j ∉ X ∧ digons D j i)
    (inc : ∀ i j, (some i,some j) ∈ ends I ↔ i ∈ X ∧ j ∈ X ∧ digons D j i) :
    ∃ u : Nat, X.length*(X.length-1) ≤ 2*(I.length+u) ∧
      X.length*(2*k-1-X.length-(locked D X).length)+u ≤
        (hitSizes (belongs X) (groups D X) E).sum := by
  obtain ⟨le,upper⟩ := internal_mass d nx inc
  have rows := outer_rows deg
  have low : (X.map (entries D (groups D X))).sum ≤
      (hitSizes (belongs X) (groups D X) E).sum := by
    apply group_lower nx
    intro j hj i hi arc
    obtain ⟨out,free⟩ := of_decide_eq_true (List.mem_filter.mp hj).2
    exact (ex i j).mpr ⟨hi,out,arc,Classical.byContradiction
      fun neg => free ⟨i,hi,arc,neg⟩⟩
  refine ⟨X.length*(X.length-1) - (X.map (entries D X)).sum,by omega,?_⟩
  by_cases empty : X.length = 0
  · simp [empty]
  have ar : 2*k-2 = (2*k-1-X.length-(locked D X).length)+(X.length-1)+(locked D X).length := by
    omega
  have mul := congrArg (X.length * ·) ar
  simp only [Nat.mul_add] at mul
  omega

end Spanning.Euler
