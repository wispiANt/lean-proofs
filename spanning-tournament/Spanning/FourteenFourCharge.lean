module

public import Spanning.UniformRows

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {D T : Digraph n} {X Y R A B C : List (Fin n)}

/-- Every available head of high internal score has several flexible
exits into the separator. -/
theorem fourteen_exits (hk : 13 ≤ k) (d : Semicomplete D) (h : Strong D (2*k-1))
    (t : Tournament T) (b : Bad k T X Y) (nb : B.Nodup)
    (mb : ∀ i, i ∈ B ↔ i ∈ R ∧ i ∈ Y)
    (mc : ∀ i, i ∈ C ↔ i ∈ R ∧ i ∉ X ∧ i ∉ Y)
    (closed : ∀ i ∈ R, ∀ j, Flex T D i j → j ∈ R)
    (y) (hy : y ∈ B) (dy : indeg T y ≤ k) (q : (k-2)/2 ≤ entries T B y) :
    (k-2)/2+k ≤ B.length + (C.filter fun z => decide (Flex T D y z)).length := by
  let P := (List.finRange n).filter fun j => decide (T j y)
  let W := B.filter fun j => decide (T y j)
  let E := C.filter fun j => decide (Flex T D y j)
  let H := (List.finRange n).filter fun j => decide (D j y)
  obtain ⟨yr,yy⟩ := (mb y).mp hy
  have sub : H ⊆ P ++ W ++ E := by
    intro j hj
    have jy : D j y := of_decide_eq_true (List.mem_filter.mp hj).2
    simp only [List.mem_append]
    rcases t.1.2 j y (fun e => d.1 y (e ▸ jy)) with e|e
    · exact .inl (.inl (List.mem_filter.mpr ⟨List.mem_finRange j,decide_eq_true e⟩))
    have flex : Flex T D y j := ⟨e,jy⟩
    have jr := closed y yr j flex
    by_cases jy' : j ∈ Y
    · exact .inl (.inr (List.mem_filter.mpr ⟨(mb j).mpr ⟨jr,jy'⟩,decide_eq_true e⟩))
    have jx : j ∉ X := fun hx => t.2 j y (b.cross j hx y yy) e
    exact .inr (List.mem_filter.mpr ⟨(mc j).mpr ⟨jr,jx,jy'⟩,decide_eq_true flex⟩)
  have nd : H.Nodup := (List.nodup_finRange n).filter _
  have card := nd.length_le_of_subset sub
  rw [List.length_append,List.length_append] at card
  let I := B.filter fun j => decide (T j y)
  have all : (y :: (I ++ W)).Nodup := by
    refine List.nodup_cons.mpr ⟨by simp [I,W,t.1.1],List.nodup_append.mpr
      ⟨nb.filter _,nb.filter _,?_⟩⟩
    intro i hi j hj eq
    subst j
    exact t.2 i y (of_decide_eq_true (List.mem_filter.mp hi).2)
      (of_decide_eq_true (List.mem_filter.mp hj).2)
  have incl : y :: (I ++ W) ⊆ B := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl|e
    · exact hy
    exact (List.mem_append.mp e).elim (fun e => (List.mem_filter.mp e).1)
      (fun e => (List.mem_filter.mp e).1)
  have small := all.length_le_of_subset incl
  rw [List.length_cons,List.length_append] at small
  have pred := strong_indeg h d.1 y
  rw [indeg_eq_filter] at pred dy
  change 2*k-1 ≤ H.length at pred
  change P.length ≤ k at dy
  change (k-2)/2 ≤ I.length at q
  change (k-2)/2+k ≤ B.length + E.length
  omega

/-- There are at most two wins from a source of size four to the separator. -/
theorem fourteen_wins (t : Tournament T) (b : Bad k T X Y) (eq : X.length = 4)
    (nc : C.Nodup) (out : ∀ i ∈ C, i ∉ X ∧ i ∉ Y)
    (deg : ∀ i, k ≤ indeg T i) : (C.map (entries T X)).sum ≤ 2 := by
  have total (x) (hx : x ∈ X) :
      entries (rev T) X x + entries (rev T) C x ≤ 2 := by
    let P := X.filter fun i => decide (T x i)
    let Q := C.filter fun i => decide (T x i)
    have np : (P ++ Q).Nodup := List.nodup_append.mpr
      ⟨b.nx.filter _,nc.filter _,fun i hi j hj e =>
        (out j (List.mem_filter.mp hj).1).1 (e ▸ (List.mem_filter.mp hi).1)⟩
    have nd : ((P ++ Q) ++ Y).Nodup := by
      refine List.nodup_append.mpr ⟨np,b.ny,?_⟩
      intro i hi j hj e
      subst j
      rcases List.mem_append.mp hi with p|q
      · exact b.disjoint t i (List.mem_filter.mp p).1 hj
      exact (out i (List.mem_filter.mp q).1).2 hj
    have sub : (P ++ Q) ++ Y ⊆ (List.finRange n).filter fun j => decide (T x j) := by
      intro i hi
      refine List.mem_filter.mpr ⟨List.mem_finRange i,?_⟩
      rcases List.mem_append.mp hi with pq|iy
      · exact (List.mem_append.mp pq).elim (fun p => (List.mem_filter.mp p).2)
          (fun q => (List.mem_filter.mp q).2)
      exact decide_eq_true (b.cross x hx i iy)
    have bound : P.length + Q.length + Y.length ≤ indeg (rev T) x := by
      rw [indeg_eq_filter]
      have := nd.length_le_of_subset sub
      rw [List.length_append,List.length_append] at this
      exact this
    have := indeg_add_rev t x
    have := deg x
    have := b.size
    change P.length + Q.length ≤ 2
    omega
  have sum (S : List (Fin n)) (sx : S ⊆ X) :
      (S.map (entries (rev T) X)).sum + (S.map (entries (rev T) C)).sum ≤ 2*S.length := by
    induction S with
    | nil => simp
    | cons i s ih =>
      have := ih (fun _ e => sx (List.mem_cons_of_mem _ e))
      have := total i (sx (by simp))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have := sum X (fun _ e => e)
  have count := internal_count (rev_tournament t) b.nx
  rw [eq] at count
  rw [entries_swap]
  omega

/-- Each flexible exit with no triangle either costs a win from X or
forces an additional exterior predecessor at the separator vertex. -/
theorem fourteen_charge (hk : 13 ≤ k) (d : Semicomplete D) (h : Strong D (2*k-1))
    (t : Tournament T) (sub : Subgraph T D) (b : Bad k T X Y) (eq : X.length = 4)
    (nr : R.Nodup) (nc : C.Nodup) (cr : C ⊆ R)
    (out : ∀ i ∈ C, i ∉ X ∧ i ∉ Y) (deg : ∀ i, k ≤ indeg T i)
    (closed : ∀ i ∈ R, ∀ j, Flex T D i j → j ∈ R) (cap : ∀ i ∈ R, indeg T i ≤ k+1)
    (small : R.length ≤ 2*k-1) (x) (hx : x ∈ X) (xr : x ∈ R) (y)
    (q : Nat) (many : q+2 ≤ (C.filter fun z => decide (Flex T D y z)).length)
    (no : ∀ z ∈ C, Flex T D y z → (∀ i ∈ X, T z i) → ¬ D x z) :
    (C.map (entries T R)).sum + max ((2*k-R.length)*C.length)
      (C.length-(R.length-(2*k-1))) + q ≤ (k+1)*C.length := by
  let p := fun z => decide (Flex T D y z)
  have sum (S : List (Fin n)) (sc : S ⊆ C) :
      (S.map (entries T R)).sum + (2*k-R.length)*S.length + (S.filter p).length ≤
        (k+1)*S.length + (S.map (entries T X)).sum := by
    induction S with
    | nil => simp
    | cons i s ih =>
      have := ih (fun _ e => sc (List.mem_cons_of_mem _ e))
      have ic := sc (List.mem_cons_self ..)
      have bound := cap i (cr ic)
      have cost := (retained_row (by omega) d h t nr (by simp : [x].Nodup)
        (by simpa) closed i (cr ic)).1
      have pay : p i = true → 1 ≤ entries (rev (Forced D)) [x] i + entries T X i := by
        intro pi
        by_cases all : ∀ j ∈ X, T i j
        · have forced : rev (Forced D) x i := ⟨sub i x (all x hx),no i ic (of_decide_eq_true pi) all⟩
          simp [entries,forced]
        have pos : 0 < entries T X i := by
          apply Classical.byContradiction
          intro zero
          apply all
          intro j jx
          have neq : i ≠ j := fun e => (out i ic).1 (e.symm ▸ jx)
          apply (t.1.2 i j neq).resolve_right
          intro ji
          exact zero (List.length_pos_of_mem (List.mem_filter.mpr ⟨jx,decide_eq_true ji⟩))
        omega
      cases e : p i <;> simp only [List.map_cons,List.sum_cons,List.length_cons,List.filter_cons,
        e,ite_true,ite_false,Bool.false_eq_true,Nat.mul_succ]
      · omega
      · have := pay e
        omega
  have := sum C (fun _ e => e)
  have := fourteen_wins t b eq nc out deg
  have := Nat.mul_le_mul_right C.length (show 1 ≤ 2*k-R.length by omega)
  change q+2 ≤ (C.filter p).length at many
  omega

end Spanning
