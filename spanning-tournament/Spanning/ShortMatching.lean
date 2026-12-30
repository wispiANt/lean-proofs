module

public import Spanning.ShortWeight

@[expose] public section
namespace Spanning.Euler
open Classical
variable {n k d : Nat} {D : Digraph n}

private theorem surplus_edge (hk : 1 ≤ k) (hd : 3 ≤ d) (small : 2*d < k)
    (hn : n = 2*k+d) (sc : Semicomplete D) (h : Strong D (2*k-1))
    (L Q : List (Fin n)) (size : L.length + Q.length < n)
    (all : ∀ j, j ∉ Q → weight D j < 2*k) :
    ∃ i j, i ∉ L ∧ j ∉ Q ∧ 2*k < weight D i ∧ 2*k < weight (rev D) j ∧ D i j ∧ D j i := by
  let R := (List.finRange n).filter fun i => decide (2*k < weight D i)
  let B := (List.finRange n).filter fun i => decide (weight D i < 2*k)
  have bounds : B.length ≤ R.length ∧ d+1 ≤ R.length :=
    short_surplus hk hd small hn sc h
  obtain ⟨Z,A,nz,na,za,mz,ma⟩ := split_vertices R (· ∈ L) ((List.nodup_finRange n).filter _)
  have zl := nz.length_le_of_subset (l₂ := L)
    (fun i hi => ((mz i).mp hi).2)
  obtain ⟨U,V,nu,nv,uv,mu,mv⟩ := split_vertices (List.finRange n) (· ∈ Q)
    (List.nodup_finRange n)
  rw [List.length_finRange] at uv
  have uq := nu.length_le_of_subset (l₂ := Q) (fun i hi => ((mu i).mp hi).2)
  have vb := nv.length_le_of_subset (l₂ := B)
    (fun i hi => List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (all i ((mv i).mp hi).2)⟩)
  have high (i) (ia : i ∈ A) : 2*k < weight D i :=
    of_decide_eq_true (List.mem_filter.mp ((ma i).mp ia).1).2
  have low (i) (iv : i ∈ V) := all i ((mv i).mp iv).2
  have dis (i) (iv : i ∈ V) (ia : i ∈ A) := Nat.lt_asymm (low i iv) (high i ia)
  have nd : (V ++ A).Nodup := List.nodup_append.mpr
    ⟨nv,na,fun i iv j ja e => dis i iv (e.symm ▸ ja)⟩
  apply Classical.byContradiction
  intro no
  have le := separated h nd (by omega) (by omega) dis (by
    intro i ia j jv e
    have w := low j jv
    have := weights_sum sc j
    refine no ⟨i,j,((ma i).mp ia).2,((mv j).mp jv).2,high i ia,by omega,e,?_⟩
    apply Classical.byContradiction
    intro bad
    have forced : Forced D i j := ⟨e,bad⟩
    have pos : 0 < indeg (Forced D) j := by
      rw [indeg_eq_filter]
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true forced⟩)
    have := strong_indeg h sc.1 j
    unfold weight at w
    omega)
  omega

/-- Use a perfect matching with unrestricted dummy pairs. A deficient
tail or head instead requires a digon whose opposite end can donate. -/
theorem short_matching (hk : 1 ≤ k) (hd : 3 ≤ d) (small : 2*d < k)
    (hn : n = 2*k+d) (sc : Semicomplete D) (h : Strong D (2*k-1)) :
    ∃ M : List (Fin n × Fin n), M.length = n ∧ (M.map Prod.fst).Nodup ∧
      (M.map Prod.snd).Nodup ∧ ∀ i j, (i,j) ∈ M →
      (weight (rev D) i < 2*k ∨ weight D j < 2*k) →
      2*k < weight D i ∧ 2*k < weight (rev D) j ∧ D i j ∧ D j i := by
  let E : Digraph n := fun i j => (weight (rev D) i < 2*k ∨ weight D j < 2*k) →
      2*k < weight D i ∧ 2*k < weight (rev D) j ∧ D i j ∧ D j i
  have avoid (L Q : List (Fin n)) (lt : L.length + Q.length < n) :
      ∃ i j, i ∉ L ∧ j ∉ Q ∧ E i j := by
    by_cases all : ∀ j, j ∉ Q → weight D j < 2*k
    · obtain ⟨i,j,a,b,e⟩ := surplus_edge hk hd small hn sc h L Q lt all
      exact ⟨i,j,a,b,fun _ => e⟩
    by_cases dual : ∀ i, i ∉ L → weight (rev D) i < 2*k
    · obtain ⟨j,i,b,a,u,v,f,g⟩ := surplus_edge hk hd small hn (rev_sc sc)
        (rev_strong h) Q L (by omega) dual
      exact ⟨i,j,a,b,fun _ => ⟨v,u,f,g⟩⟩
    obtain ⟨i,hi⟩ := Classical.not_forall.mp dual
    obtain ⟨j,hj⟩ := Classical.not_forall.mp all
    obtain ⟨a,ni⟩ := Classical.not_imp.mp hi
    obtain ⟨b,nj⟩ := Classical.not_imp.mp hj
    exact ⟨i,j,a,b,fun e => (e.elim ni nj).elim⟩
  obtain ⟨M,l,a,b,e⟩ := konig avoid
  exact ⟨M,l,a,b,fun i j m => e (i,j) m⟩

end Spanning.Euler
