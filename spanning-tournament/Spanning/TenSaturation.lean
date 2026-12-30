module

public import Spanning.TenCount

@[expose] public section
namespace Spanning.Ten
open Classical
variable {n : Nat} {D T : Digraph n} {R X Y F C : List (Fin n)}

private theorem sum_cap {g : Nat} (P : List (Fin n)) (f : Fin n → Nat)
    (le : ∀ i ∈ P, f i ≤ g) :
    (P.map f).sum ≤ g*P.length ∧ ((P.map f).sum = g*P.length → ∀ i ∈ P, f i = g) := by
  induction P with
  | nil => simp
  | cons i l ih =>
    have a := le i (by simp)
    obtain ⟨b,e⟩ := ih (fun _ h => le _ (List.mem_cons.mpr (.inr h)))
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ]
    refine ⟨by omega,?_⟩
    rintro eq j hj
    rcases List.mem_cons.mp hj with rfl|m
    · omega
    · exact e (by omega) j m

/-- Equality in all three internal predecessor budgets makes the
six remaining vertices separator vertices, each with indegree eleven. -/
private theorem saturate (d : Semicomplete D) (h : Strong D 19) (t : Tournament T)
    (b : Bad 10 T X Y) (lx : X.length = 3) (one : ∀ x ∈ X, entries T X x = 1)
    (fy : F ⊆ Y) (lf : 10 ≤ F.length) (low : ∀ y ∈ F, indeg T y = 10)
    (eq : R = X ++ F ++ C) (nr : R.Nodup) (lr : R.length = 19)
    (closed : ∀ i ∈ R, ∀ j, Flex T D i j → j ∈ R) (cap : ∀ i ∈ R, indeg T i ≤ 11) :
    C.length = 6 ∧ (∀ z ∈ C, z ∉ Y ∧ indeg T z = 11) ∧
    (∀ y ∈ F, entries T R y = 9) ∧
    ∀ z ∈ F ++ C, ∀ w ∈ R, w ≠ z → D w z := by
  have sizes := congrArg List.length eq
  simp only [List.length_append] at sizes
  have fr : F ⊆ R := fun i hi => by simp [eq,hi]
  have cr : C ⊆ R := fun i hi => by simp [eq,hi]
  have row (i) (ir : i ∈ R) : entries T R i + 1 ≤ indeg T i := by
    have := (exterior d h t nr closed i ir).1
    omega
  have cost (x) (hx : x ∈ X) :
      entries T R x ≤ 1+C.length ∧
      (entries T R x = 1+C.length → ∀ z ∈ C, z ∉ Y) := by
    let P := R.filter fun j => decide (T j x)
    let A := X.filter fun j => decide (T j x)
    have nd : P.Nodup := nr.filter _
    have sub : P ⊆ A ++ C := by
      intro i hi
      obtain ⟨ir,e⟩ := List.mem_filter.mp hi
      rw [eq,List.mem_append,List.mem_append] at ir
      rcases ir with (ix|fi)|ci
      · exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨ix,e⟩))
      · exact False.elim (t.2 x i (b.cross x hx i (fy fi)) (of_decide_eq_true e))
      · exact List.mem_append.mpr (.inr ci)
    have l : A.length = 1 := one _ hx
    have := nd.length_le_of_subset sub
    rw [List.length_append] at this
    change P.length ≤ 1+C.length ∧ (P.length = 1+C.length → _)
    refine ⟨by omega,?_⟩
    intro full z zc zy
    have fresh : z ∉ P := fun e => t.2 x z (b.cross x hx z zy)
      (of_decide_eq_true (List.mem_filter.mp e).2)
    have inc : z :: P ⊆ A ++ C := by
      intro i hi
      rcases List.mem_cons.mp hi with rfl|e
      · exact List.mem_append.mpr (.inr zc)
      · exact sub e
    have := (List.nodup_cons.mpr ⟨fresh,nd⟩).length_le_of_subset inc
    rw [List.length_cons,List.length_append] at this
    omega
  obtain ⟨a,sa⟩ := sum_cap (g := 7) X (entries T R) (fun x hx => by
    have := (cost x hx).1
    omega)
  obtain ⟨b',sb⟩ := sum_cap (g := 9) F (entries T R) (fun y hy => by
    have := low y hy
    have := row y (fr hy)
    omega)
  obtain ⟨c,sc⟩ := sum_cap (g := 10) C (entries T R) (fun z hz => by
    have := cap z (cr hz)
    have := row z (cr hz)
    omega)
  have total := internal_count t nr
  have split : (R.map (entries T R)).sum =
      (X.map (entries T R)).sum + (F.map (entries T R)).sum + (C.map (entries T R)).sum := by
    conv => lhs; arg 1; arg 2; rw [eq]
    simp only [List.map_append,List.sum_append]
  rw [split,lr] at total
  have lc : C.length = 6 := by omega
  specialize sa (by omega)
  specialize sb (by omega)
  specialize sc (by omega)
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos b.lx
  have sep := (cost x hx).2 (by rw [sa x hx,lc])
  have high (z) (hz : z ∈ C) : indeg T z = 11 := by
    have := sc z hz
    have := row z (cr hz)
    have := cap z (cr hz)
    omega
  refine ⟨lc,fun z hz => ⟨sep z hz,high z hz⟩,sb,?_⟩
  intro z hz
  rcases List.mem_append.mp hz with f|c
  · exact (exterior d h t nr closed z (fr f)).2.2 lr (by rw [sb _ f,low _ f])
  · exact (exterior d h t nr closed z (cr c)).2.2 lr (by rw [sc _ c,high _ c])

/-- A head of degree eleven allows one flip. Otherwise the saturated
closure contains a flexible triangle through a high separator vertex. -/
theorem triangle_choice (hn : 36 ≤ n) (d : Semicomplete D) (h : Strong D 19)
    (m : Minimum T D) (b : Bad 10 T X Y) (lx : X.length = 3)
    (low : ∀ x ∈ X, indeg T x = 10 ∧ entries T X x = 1)
    (_sep : ∀ z, z ∉ X → z ∉ Y → ∀ x ∈ X, T z x) :
    ∃ x ∈ X, ∃ y ∈ Y, D y x ∧ (indeg T y = 11 ∨
      (indeg T y = 10 ∧ ∃ z, z ∉ X ∧ z ∉ Y ∧ indeg T z = 11 ∧ T y z ∧ D z y ∧ D x z)) := by
  let reach (v : Fin n) := ∃ x ∈ X, Reach (Flex T D) [] x v
  have start (x) (hx : x ∈ X) : reach x := ⟨x,hx,.refl (by simp)⟩
  have ext (i) (ri : reach i) (j) (e : Flex T D i j) : reach j := by
    obtain ⟨x,hx,p⟩ := ri
    exact ⟨x,hx,.step p e (by simp)⟩
  have upper (i) (ri : reach i) : indeg T i ≤ 11 := by
    obtain ⟨x,hx,p⟩ := ri
    have := reachable_bound m p
    rw [(low x hx).1] at this
    exact this
  obtain ⟨F,nf,len,hit⟩ := available m.1 h b b.nx (fun _ e => e) b.lx
  have fy : F ⊆ Y := fun i hi => (hit i hi).1
  have lf : 10 ≤ F.length := by have := b.size; omega
  have rf (i) (hi : i ∈ F) : reach i := by
    obtain ⟨iy,x,hx,e⟩ := hit i hi
    exact ext x (start x hx) i ⟨b.cross x hx i iy,e⟩
  by_cases high : ∃ i ∈ F, indeg T i = 11
  · obtain ⟨i,hi,e⟩ := high
    obtain ⟨iy,x,hx,ix⟩ := hit i hi
    exact ⟨x,hx,i,iy,ix,.inl e⟩
  have lowF (i) (hi : i ∈ F) : indeg T i = 10 := by
    have := minimum_indeg (k := 10) (by decide) (by omega) d h m i
    have := upper i (rf i hi)
    have ne : indeg T i ≠ 11 := fun e => high ⟨i,hi,e⟩
    omega
  let C := (List.finRange n).filter fun i => decide (reach i ∧ i ∉ X ∧ i ∉ F)
  have nc : C.Nodup := (List.nodup_finRange n).filter _
  have mc (i) : i ∈ C ↔ reach i ∧ i ∉ X ∧ i ∉ F := by simp [C,List.mem_finRange]
  let R := X ++ F ++ C
  have mr (i) : i ∈ R ↔ reach i := by
    simp only [R,List.mem_append,mc]
    have a := start i
    have e := rf i
    grind
  have nd : (X ++ F).Nodup := List.nodup_append.mpr
    ⟨b.nx,nf,fun i hi j hj e => b.disjoint m.1 i hi (e.symm ▸ fy hj)⟩
  have nr : R.Nodup := by
    refine List.nodup_append.mpr ⟨nd,nc,?_⟩
    intro i hi j hj e
    subst j
    exact (List.mem_append.mp hi).elim ((mc i).mp hj).2.1 ((mc i).mp hj).2.2
  have closed (i) (hi : i ∈ R) (j) (e : Flex T D i j) : j ∈ R :=
    (mr j).mpr (ext i ((mr i).mp hi) j e)
  have cap (i) (hi : i ∈ R) : indeg T i ≤ 11 := upper i ((mr i).mp hi)
  have size := reach_size d h m.1 hn nr nd (fun _ e => List.mem_append.mpr (.inl e))
    (by rw [List.length_append]; omega) closed cap (fun i hi =>
      (List.mem_append.mp hi).elim (fun e => (low i e).1) (lowF i))
  obtain ⟨lc,highC,deg,all⟩ := saturate d h m.1 b lx (fun i hi => (low i hi).2)
    fy lf lowF (C := C) rfl nr size closed cap
  obtain ⟨y,hy,z,hz,yz⟩ : ∃ y ∈ F, ∃ z ∈ C, T y z := by
    apply Classical.byContradiction
    intro none
    have allC (i) (hi : i ∈ F) (z) (hz : z ∈ C) : T z i :=
      (m.1.1.2 z i (fun e => ((mc z).mp hz).2.2 (e.symm ▸ hi))).resolve_right
        (fun e => none ⟨i,hi,z,hz,e⟩)
    have zero (i) (hi : i ∈ F) : entries T F i = 0 := by
      let P := F.filter fun v => decide (T v i)
      have nd' : (X ++ P ++ C).Nodup := by
        refine List.nodup_append.mpr ⟨List.nodup_append.mpr
          ⟨b.nx,nf.filter _,fun a ha j hj e =>
            b.disjoint m.1 a ha (e.symm ▸ fy (List.mem_filter.mp hj).1)⟩,nc,?_⟩
        intro a ha j hj e
        subst j
        exact (List.mem_append.mp ha).elim ((mc a).mp hj).2.1
          (fun p => ((mc a).mp hj).2.2 (List.mem_filter.mp p).1)
      have sub : X ++ P ++ C ⊆ R.filter (fun v => decide (T v i)) := by
        intro v hv
        apply List.mem_filter.mpr
        simp only [List.mem_append] at hv
        rcases hv with (vx|p)|vc
        · exact ⟨(mr v).mpr (start v vx),decide_eq_true (b.cross v vx i (fy hi))⟩
        · exact ⟨(mr v).mpr (rf v (List.mem_filter.mp p).1),(List.mem_filter.mp p).2⟩
        · exact ⟨(mr v).mpr ((mc v).mp vc).1,decide_eq_true (allC i hi v vc)⟩
      have le := nd'.length_le_of_subset sub
      simp only [List.length_append] at le
      change X.length + P.length + C.length ≤ entries T R i at le
      change P.length = 0
      have eqdeg : entries T R i = 9 := deg i hi
      rw [eqdeg,lx,lc] at le
      omega
    have := (score_limit m.1 nf (g := 0) (fun i hi => Nat.le_of_eq (zero i hi))).1
    omega
  obtain ⟨yy,x,hx,yx⟩ := hit y hy
  have yz' : y ≠ z := fun e => m.1.1.1 z (e ▸ yz)
  have zR := (mr z).mpr ((mc z).mp hz).1
  have xR := (mr x).mpr (start x hx)
  have zx := ((mc z).mp hz).2.1
  have zy := (highC z hz).1
  have back := all y (List.mem_append.mpr (.inl hy)) z zR (Ne.symm yz')
  have forward := all z (List.mem_append.mpr (.inr hz)) x xR (fun e => zx (e ▸ hx))
  exact ⟨x,hx,y,yy,yx,.inr ⟨lowF y hy,z,zx,zy,(highC z hz).2,yz,back,forward⟩⟩

end Spanning.Ten
