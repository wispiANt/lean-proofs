module

public import Spanning.Semidegree

@[expose] public section
namespace Spanning
open Classical
variable {D T : Digraph 9} {A B C : List (Fin 9)}

/-- Seven predecessors among eight other vertices leave at most one exception. -/
private theorem missing_unique (h : Strong D 7) (loopless : ∀ x, ¬ D x x)
    (x y z : Fin 9) (yx : y ≠ x) (zx : z ≠ x) (my : ¬ D y x) (mz : ¬ D z x) :
    y = z := by
  apply Classical.byContradiction
  intro yz
  let p := (List.finRange 9).filter fun a => decide (D a x)
  have deg : 7 ≤ p.length := indeg_eq_filter D x ▸ strong_indeg h loopless x
  have nd : p.Nodup := (List.nodup_finRange _).filter _
  have all : (y :: z :: x :: p).Nodup := by
    have mx : x ∉ p := by simp [p,loopless]
    have ny : y ∉ p := by simp [p,my]
    have nz : z ∉ p := by simp [p,mz]
    simp [nd,yx,zx,yz,mx,ny,nz]
  have sub : y :: z :: x :: p ⊆ List.finRange 9 := fun a _ => List.mem_finRange a
  have bound := all.length_le_of_subset sub
  simp only [List.length_cons,List.length_finRange] at bound
  omega

/-- Two predicates each missing at most one point have a common witness on a triple. -/
private theorem pick_three (nd : C.Nodup) (len : C.length = 3) (P Q : Fin 9 → Prop)
    (p : ∀ u ∈ C, ∀ v ∈ C, ¬ P u → ¬ P v → u = v)
    (q : ∀ u ∈ C, ∀ v ∈ C, ¬ Q u → ¬ Q v → u = v) :
    ∃ z ∈ C, P z ∧ Q z := by
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c, C = [a,b,c] := by
    cases C with
    | nil => simp at len
    | cons a l =>
      cases l with
      | nil => simp at len
      | cons b l =>
        cases l with
        | nil => simp at len
        | cons c l =>
          have emp : l = [] := by cases l <;> simp_all <;> omega
          exact ⟨a,b,c,by rw [emp]⟩
  have ma : a ∈ [a,b,c] := by simp
  have mb : b ∈ [a,b,c] := by simp
  have mc : c ∈ [a,b,c] := by simp
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  apply Classical.byContradiction
  intro no
  have miss (i) (hi : i ∈ [a,b,c]) : ¬ (P i ∧ Q i) := fun e => no ⟨i,hi,e⟩
  obtain ⟨⟨ab,ac⟩,bc,_⟩ := nd
  by_cases pa : P a
  · have qa : ¬ Q a := fun u => miss a ma ⟨pa,u⟩
    have qb : Q b := Classical.byContradiction fun u => ab (q a ma b mb qa u)
    have qc : Q c := Classical.byContradiction fun u => ac (q a ma c mc qa u)
    exact bc (p b mb c mc (fun u => miss b mb ⟨u,qb⟩) (fun u => miss c mc ⟨u,qc⟩))
  · have pb : P b := Classical.byContradiction fun u => ab (p a ma b mb pa u)
    have pc : P c := Classical.byContradiction fun u => ac (p a ma c mc pa u)
    exact bc (q b mb c mc (fun u => miss b mb ⟨pb,u⟩) (fun u => miss c mc ⟨pc,u⟩))

/-- Reverse directions are available around a transversal triangle of a
cyclic blow-up into three triples. -/
theorem nine_flex (d : Semicomplete D) (h : Strong D 7) (t : Tournament T)
    (sub : Subgraph T D) (_na : A.Nodup) (nb : B.Nodup) (nc : C.Nodup)
    (la : A.length = 3) (lb : B.length = 3) (lc : C.length = 3)
    (ab : ∀ x ∈ A, ∀ y ∈ B, T x y) (bc : ∀ y ∈ B, ∀ z ∈ C, T y z)
    (ca : ∀ z ∈ C, ∀ x ∈ A, T z x) :
    ∃ x ∈ A, ∃ y ∈ B, ∃ z ∈ C, D y x ∧ D z y ∧ D x z := by
  obtain ⟨x,hx⟩ : ∃ x, x ∈ A := by
    cases A with
    | nil => contradiction
    | cons a _ => exact ⟨a,by simp⟩
  have diff (i j) (e : T i j) : j ≠ i := by
    intro eq
    subst j
    exact t.1.1 _ e
  obtain ⟨y,hy,yx,_⟩ := pick_three nb lb (fun y => D y x) (fun _ => True)
    (fun i hi j hj => missing_unique h d.1 x i j (diff _ _ (ab x hx i hi)) (diff _ _ (ab x hx j hj)))
    (fun _ _ _ _ empty => False.elim (empty trivial))
  have neq (i) (hi : i ∈ C) : i ≠ x := by
    have e := sub i x (ca i hi x hx)
    intro eq
    subst i
    exact d.1 x e
  obtain ⟨z,hz,zy,xz⟩ := pick_three nc lc (fun z => D z y) (fun z => D x z)
    (fun i hi j hj => missing_unique h d.1 y i j (diff _ _ (bc y hy i hi)) (diff _ _ (bc y hy j hj)))
    (fun i hi j hj => missing_unique (rev_strong h) d.1 x i j (neq i hi) (neq j hj))
  exact ⟨x,hx,y,hy,z,hz,yx,zy,xz⟩

end Spanning
