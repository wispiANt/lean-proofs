module

public import Spanning.SelectEdge

@[expose] public section
namespace Spanning
open Classical
variable {n k w : Nat} {T : Digraph n} {X Y R A B C F H W L : List (Fin n)}

/-- Count internal predecessors, all vertices of L, and one further
predecessor at each marked head. -/
theorem block_count_row (t : Tournament T) (b : Bad k T X Y) (i) (iy : i ∈ Y)
    (nw : W.Nodup) (nl : L.Nodup) (lx : L ⊆ X) (dis : ∀ j ∈ L, j ∉ W)
    (hit : i ∈ H → ∃ j ∈ Y, j ∉ W ∧ T j i) :
    entries T W i + L.length + (if i ∈ H then 1 else 0) ≤ indeg T i := by
  let P := W.filter fun j => decide (T j i)
  let Q := (List.finRange n).filter fun j => decide (T j i)
  have pred (j) : j ∈ Q ↔ T j i := by simp [Q,List.mem_finRange]
  have mp (j) : j ∈ P ↔ j ∈ W ∧ T j i := by simp [P]
  have nd : (P ++ L).Nodup := by
    refine List.nodup_append.mpr ⟨nw.filter _,nl,?_⟩
    intro a ha c hc eq
    subst c
    exact dis a hc ((mp a).mp ha).1
  have sub : P ++ L ⊆ Q := by
    intro j hj
    apply (pred j).mpr
    rcases List.mem_append.mp hj with p|l
    · exact ((mp j).mp p).2
    · exact b.cross j (lx l) i iy
  rw [indeg_eq_filter]
  change P.length + L.length + _ ≤ Q.length
  rw [← List.length_append]
  split
  · next hi =>
      obtain ⟨j,jy,jw,ji⟩ := hit hi
      have fresh : j ∉ P ++ L := by
        intro m
        rcases List.mem_append.mp m with p|l
        · exact jw ((mp j).mp p).1
        · exact b.disjoint t j (lx l) jy
      have ext : j :: (P ++ L) ⊆ Q := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl|h
        · exact (pred _).mpr ji
        · exact sub h
      exact (List.nodup_cons.mpr ⟨fresh,nd⟩).length_le_of_subset ext
  · exact nd.length_le_of_subset sub

/-- The extra predecessor is internal to Y, though external to B. -/
private theorem count_losses (nb : B.Nodup) (by' : B ⊆ Y) (i)
    (hit : i ∈ H → ∃ j ∈ Y, j ∉ B ∧ T j i) :
    entries T B i + (if i ∈ H then 1 else 0) ≤ entries T Y i := by
  let P := B.filter fun j => decide (T j i)
  let Q := Y.filter fun j => decide (T j i)
  have nd : P.Nodup := nb.filter _
  have sub : P ⊆ Q := by
    intro j hj
    obtain ⟨jb,e⟩ := List.mem_filter.mp hj
    exact List.mem_filter.mpr ⟨by' jb,e⟩
  split
  · next hi =>
      obtain ⟨j,jy,jb,ji⟩ := hit hi
      have fresh : j ∉ P := fun p => jb (List.mem_filter.mp p).1
      have ext : j :: P ⊆ Q := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl|h
        · exact List.mem_filter.mpr ⟨jy,decide_eq_true ji⟩
        · exact sub h
      exact (List.nodup_cons.mpr ⟨fresh,nd⟩).length_le_of_subset ext
  · exact nd.length_le_of_subset sub

private theorem sum_rows (room : X.length + w ≤ k) (rows : ∀ i ∈ B,
      entries T B i + X.length + (if i ∈ H then 1 else 0) ≤ indeg T i ∧
      entries T R i + (X.length - A.length) + (if i ∈ H then 1 else 0) ≤ indeg T i ∧
      entries T B i + (if i ∈ H then 1 else 0) ≤ entries T Y i ∧ indeg T i ≤ (k+1) ∧
      entries T R i + (X.length - A.length) + (if i ∈ H then 1 else 0) ≤
        X.length + C.length + entries T Y i)
    (strict : ∀ i ∈ F, w+1 ≤ entries T Y i → indeg T i ≤ k)
    (L : List (Fin n)) (sub : L ⊆ B) :
    ∃ e : Nat, (X.length + C.length ≤ (k-w) → e = 0) ∧
      (L.map (entries T B)).sum + (L.filter fun i => decide (i ∈ H)).length +
        (L.filter fun i => decide (i ∈ F)).length + ((k-w)-X.length)*e + X.length*L.length ≤
          (k+1)*L.length ∧
      (L.map (entries T R)).sum + (X.length-A.length)*L.length +
        (L.filter fun i => decide (i ∈ H)).length + (L.filter fun i => decide (i ∈ F)).length ≤
          (k+1)*L.length + e := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons i l ih =>
    obtain ⟨e,zero,small,large⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    obtain ⟨first,second,loss,cap,ext⟩ := rows i (sub (by simp))
    by_cases hi : i ∈ F
    · by_cases high : indeg T i = (k+1) ∧ (k-w) < X.length + C.length
      · have few : entries T Y i < w+1 := Nat.lt_of_not_ge fun ge =>
          Nat.not_le_of_gt (show k < indeg T i by omega) (strict i hi ge)
        refine ⟨e+1,by omega,?_⟩
        by_cases h : i ∈ H <;> simp only [h,hi,List.map_cons,List.sum_cons,List.filter_cons,
          decide_true,decide_false,ite_true,ite_false,Bool.false_eq_true,List.length_cons,
          Nat.mul_succ] at first second loss ⊢ <;> omega
      · have smallQ := strict i hi
        have keep : entries T B i + X.length + (if i ∈ H then 1 else 0) ≤ k ∧
            entries T R i + (X.length - A.length) + (if i ∈ H then 1 else 0) ≤ k := by
          by_cases two : w+1 ≤ entries T Y i
          · have := smallQ two
            omega
          omega
        refine ⟨e,zero,?_⟩
        by_cases h : i ∈ H <;> simp only [h,hi,List.map_cons,List.sum_cons,List.filter_cons,
          decide_true,decide_false,ite_true,ite_false,Bool.false_eq_true,List.length_cons,
          Nat.mul_succ] at keep ⊢ <;> omega
    · refine ⟨e,zero,?_⟩
      by_cases h : i ∈ H <;> simp only [h,hi,List.map_cons,List.sum_cons,List.filter_cons,
        decide_true,decide_false,ite_true,ite_false,Bool.false_eq_true,List.length_cons,
        Nat.mul_succ] at first second ⊢ <;> omega

private theorem marked (nd : L.Nodup) (sub : L ⊆ B) :
    L.length ≤ (B.filter fun i => decide (i ∈ L)).length :=
  nd.length_le_of_subset fun _ h => List.mem_filter.mpr ⟨sub h,decide_eq_true h⟩

/-- Simultaneously count the arcs entering B within Y and within the
whole reachable set R. A selected head of indegree k+1 with at most w
losses in Y still costs only k when X and C together have size at most k−w.
Only count the remaining exceptions in e. -/
theorem block_b_at (room : X.length + w ≤ k) (t : Tournament T) (b : Bad k T X Y)
    (nr : R.Nodup) (na : A.Nodup) (nb : B.Nodup) (nf : F.Nodup) (nh : H.Nodup)
    (ma : ∀ i, i ∈ A ↔ i ∈ R ∧ i ∈ X) (mb : ∀ i, i ∈ B ↔ i ∈ R ∧ i ∈ Y)
    (mc : ∀ i, i ∈ C ↔ i ∈ R ∧ i ∉ X ∧ i ∉ Y)
    (fb : F ⊆ B) (hb : H ⊆ B) (hit : ∀ i ∈ H, ∃ j ∈ Y, j ∉ B ∧ T j i)
    (cap : ∀ i ∈ R, indeg T i ≤ (k+1))
    (strict : ∀ i ∈ F, w+1 ≤ entries T Y i → indeg T i ≤ k) :
    ∃ e : Nat, (X.length + C.length ≤ (k-w) → e = 0) ∧ B.length*B.length + 2*(H.length+F.length+((k-w)-X.length)*e +
      X.length*B.length) ≤ (2*k+3)*B.length ∧
      (B.map (entries T R)).sum + (X.length-A.length)*B.length + H.length + F.length ≤
        (k+1)*B.length + e := by
  obtain ⟨I,L,ni,nl,part,mi,ml⟩ := split_vertices X (· ∈ R) b.nx
  have ai : A ⊆ I := fun i h => (mi _).mpr ((ma i).mp h).symm
  have ia : I ⊆ A := fun i h => (ma _).mpr ((mi i).mp h).symm
  have len : L.length = X.length - A.length := by
    have := na.length_le_of_subset ai
    have := ni.length_le_of_subset ia
    omega
  have by' : B ⊆ Y := fun i h => ((mb i).mp h).2
  have lx : L ⊆ X := fun i h => ((ml i).mp h).1
  have dis (j) (hj : j ∈ X) : j ∉ B := fun jb => b.disjoint t j hj (by' jb)
  have ext (i) (hi : i ∈ H) : ∃ j ∈ Y, j ∉ R ∧ T j i := by
    obtain ⟨j,jy,jb,ji⟩ := hit i hi
    exact ⟨j,jy,fun jr => jb ((mb j).mpr ⟨jr,jy⟩),ji⟩
  obtain ⟨e,zero,small,large⟩ := sum_rows (C := C) (R := R) (A := A) (B := B) (H := H) room (by
    intro i hi
    have first := block_count_row t b i (by' hi) nb b.nx (fun _ h => h) dis (hit i)
    have second := block_count_row t b i (by' hi) nr nl lx (fun j hj => ((ml j).mp hj).2) (ext i)
    rw [len] at second
    have loss := count_losses nb by' i (hit i)
    refine ⟨first,second,loss,cap i ((mb i).mp hi).1,?_⟩
    have compare : entries T R i ≤ entries T B i + A.length + C.length := by
      unfold entries
      rw [← List.length_append,← List.length_append]
      apply List.Nodup.length_le_of_subset (nr.filter _)
      intro j hj
      obtain ⟨jr,e⟩ := List.mem_filter.mp hj
      simp only [List.mem_append]
      by_cases jy : j ∈ Y
      · exact .inl (.inl (List.mem_filter.mpr ⟨(mb j).mpr ⟨jr,jy⟩,e⟩))
      by_cases jx : j ∈ X
      · exact .inl (.inr ((ma j).mpr ⟨jr,jx⟩))
      exact .inr ((mc j).mpr ⟨jr,jx,jy⟩)
    have ax := na.length_le_of_subset (l₂ := X) (fun j h => ((ma j).mp h).2)
    omega)
    strict B (fun _ h => h)
  have mf := marked nf fb
  have mh := marked nh hb
  have cnt := internal_count t nb
  refine ⟨e,zero,?_⟩
  rw [Nat.add_mul,Nat.mul_assoc]
  rw [Nat.add_mul,Nat.one_mul] at small large ⊢
  omega

theorem block_b (hk : 9 ≤ k) (t : Tournament T) (b : Bad k T X Y)
    (nr : R.Nodup) (na : A.Nodup) (nb : B.Nodup) (nf : F.Nodup) (nh : H.Nodup)
    (ma : ∀ i, i ∈ A ↔ i ∈ R ∧ i ∈ X) (mb : ∀ i, i ∈ B ↔ i ∈ R ∧ i ∈ Y)
    (mc : ∀ i, i ∈ C ↔ i ∈ R ∧ i ∉ X ∧ i ∉ Y)
    (fb : F ⊆ B) (hb : H ⊆ B) (hit : ∀ i ∈ H, ∃ j ∈ Y, j ∉ B ∧ T j i)
    (cap : ∀ i ∈ R, indeg T i ≤ (k+1))
    (strict : ∀ i ∈ F, 2 ≤ entries T Y i → indeg T i ≤ k)
    (_a : 3 ≤ X.length) (u : X.length ≤ 4) :
    ∃ e : Nat, (X.length + C.length ≤ (k-1) → e = 0) ∧ B.length*B.length + 2*(H.length+F.length+((k-1)-X.length)*e +
      X.length*B.length) ≤ (2*k+3)*B.length ∧
      (B.map (entries T R)).sum + (X.length-A.length)*B.length + H.length + F.length ≤
        (k+1)*B.length + e := by
  exact block_b_at (w := 1) (by omega) t b nr na nb nf nh ma mb mc fb hb hit cap strict

end Spanning
