module

public import Spanning.SixSide
public import Spanning.UniformRows

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {T D : Digraph n} {X Y A C R V L : List (Fin n)}

private theorem perm_sum {l r : List Nat} (p : l.Perm r) : l.sum = r.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

/-- Source vertices outside the closure have at most two wins in X and C
together. Charge each separator vertex beaten by X at least once. -/
theorem upper_source (t : Tournament T) (b : Bad k T X Y) (eq : X.length = 6)
    (deg : ∀ i ∈ X, k < indeg T i) (nr : R.Nodup) (na : A.Nodup) (nc : C.Nodup)
    (ma : ∀ i, i ∈ A ↔ i ∈ R ∧ i ∈ X)
    (mc : ∀ i, i ∈ C ↔ i ∈ R ∧ i ∉ X ∧ i ∉ Y)
    (_nl : L.Nodup) (ml : ∀ i, i ∈ L ↔ i ∈ X ∧ indeg T i = k+1)
    (lr : L ⊆ R) (nv : V.Nodup) (vc : V ⊆ C) (hit : ∀ j ∈ V, ∃ i ∈ X, T i j) :
    V.length+3 ≤ L.length ∧
    (A.map (entries T R)).sum + V.length + 3 ≤ (C.length+3)*A.length := by
  have xc : (X ++ C).Nodup := List.nodup_append.mpr
    ⟨b.nx,nc,fun i hi j hj e => ((mc j).mp hj).2.1 (e ▸ hi)⟩
  have dis (i) (hi : i ∈ X ++ C) : i ∉ Y :=
    (List.mem_append.mp hi).elim (b.disjoint t i) (fun h => ((mc i).mp h).2.2)
  let W := entries (rev T) (X ++ C)
  have row (i) (ix : i ∈ X) : W i ≤ 3 ∧ (i ∉ L → W i ≤ 2) := by
    have := six_wins_bound t xc b.ny dis i (b.cross i ix)
    have := deg i ix
    have := b.size
    unfold W
    refine ⟨by omega,fun notL => ?_⟩
    have ne : indeg T i ≠ k+1 := fun e => notL ((ml i).mpr ⟨ix,e⟩)
    omega
  have score (i) (ix : i ∈ X) : entries T R i + W i ≤ 5+C.length := by
    let P := R.filter fun j => decide (T j i)
    let Q := (X ++ C).filter fun j => decide (T i j)
    have nd : (i :: (P ++ Q)).Nodup := by
      refine List.nodup_cons.mpr ⟨by simp [P,Q,t.1.1],List.nodup_append.mpr
        ⟨nr.filter _,xc.filter _,?_⟩⟩
      intro j hj l hl e
      subst l
      exact t.2 j i (of_decide_eq_true (List.mem_filter.mp hj).2)
        (of_decide_eq_true (List.mem_filter.mp hl).2)
    have sub : i :: (P ++ Q) ⊆ X ++ C := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|p
      · exact List.mem_append.mpr (.inl ix)
      rcases List.mem_append.mp p with jp|jq
      · obtain ⟨jr,ji⟩ := List.mem_filter.mp jp
        exact List.mem_append.mpr (or_iff_not_imp_left.mpr fun jx => (mc j).mpr
          ⟨jr,jx,fun jy => t.2 i j (b.cross i ix j jy) (of_decide_eq_true ji)⟩)
      exact (List.mem_filter.mp jq).1
    have := nd.length_le_of_subset sub
    simp only [List.length_cons,List.length_append] at this
    change P.length + Q.length ≤ _
    omega
  let p := fun i => decide (i ∈ A)
  let q := fun i => decide (i ∈ L)
  have sum (S : List (Fin n)) (sub : S ⊆ X) :
      (S.map W).sum ≤ 2*S.length + (S.filter q).length ∧
      ((S.filter p).map (entries T R)).sum + (S.map W).sum ≤
        2*S.length + (C.length+3)*(S.filter p).length := by
    induction S with
    | nil => simp
    | cons i S ih =>
      have ix := sub (List.mem_cons_self ..)
      have := row i ix
      have := score i ix
      have := ih (fun _ e => sub (List.mem_cons_of_mem _ e))
      have al (il : i ∈ L) : i ∈ A := (ma i).mpr ⟨lr il,ix⟩
      by_cases il : i ∈ L
      · simp [p,q,il,al il,Nat.mul_succ] at *
        omega
      have := (row i ix).2 il
      by_cases ia : i ∈ A <;> simp [p,q,ia,il,Nat.mul_succ] at * <;> omega
  have hits (S : List (Fin n)) :
      (S.filter fun i => decide (i ∈ V)).length ≤ (S.map (entries T X)).sum := by
    induction S with
    | nil => simp
    | cons i S ih =>
      by_cases iv : i ∈ V
      · obtain ⟨j,jx,ji⟩ := hit i iv
        have pos : 0 < entries T X i :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨jx,decide_eq_true ji⟩)
        simp [iv]
        omega
      simp [iv]
      omega
  have big := nv.length_le_of_subset (l₂ := C.filter fun i => decide (i ∈ V))
    (fun _ h => List.mem_filter.mpr ⟨vc h,decide_eq_true h⟩)
  have := hits C
  have total := internal_count t b.nx
  rw [eq] at total
  have sw := entries_swap (rev T) X (X ++ C)
  rw [List.map_append,List.sum_append] at sw
  change (X.map W).sum = (X.map (entries T X)).sum + (C.map (entries T X)).sum at sw
  have perm : (X.filter p).Perm A := by
    apply (List.perm_ext_iff_of_nodup (b.nx.filter _) na).mpr
    intro i
    simp [p,ma,and_comm]
  have lq : (X.filter q).length ≤ L.length :=
    List.Nodup.length_le_of_subset (b.nx.filter q) fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
  obtain ⟨one,two⟩ := sum X (fun _ hi => hi)
  rw [perm_sum (perm.map _),perm.length_eq] at two
  omega

end Spanning
