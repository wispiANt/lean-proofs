module

public import Spanning.UniformRows

@[expose] public section
namespace Spanning
open Classical
variable {n k e : Nat} {D T : Digraph n} {X Y Z U G R A : List (Fin n)}

/-- Either an active separator vertex beats almost all of U, or a
flexible tail in G supplies at least k−5 heads with one possible exception.
Each missed win in the latter group is forced in the reverse direction. -/
private theorem active_wins (t : Tournament T) (sub : Subgraph T D) (h : Strong D (2*k-1))
    (b : Bad k T X Y) (eq : X.length = 6) (big : k ≤ Y.length)
    (nu : U.Nodup) (mu : ∀ i, i ∈ U ↔ i ∈ R ∧ i ∈ Y)
    (closed : ∀ i ∈ R, ∀ j, Flex T D i j → j ∈ R)
    (exc : ∀ L : List (Fin n), L.Nodup → L ⊆ U →
        (L.filter fun i => decide (entries T Y i = 0)).length ≤ e)
    (i x : Fin n) (iy : i ∉ Y) (hx : x ∈ X) (xr : x ∈ R)
    (no : ∀ y ∈ Y, D y x → 1 ≤ entries T Y y → Flex T D y i →
      ¬ (indeg T i = k+2 ∨ 6 ≤ entries T Y i)) :
    ∃ P : List (Fin n), P.Nodup ∧ P ⊆ U ∧ (∀ j ∈ P, T i j) ∧
      (if indeg T i = k+2 then k-5-e else min (k-5-e) (U.length-5)) ≤
      P.length + entries (Forced D) U i := by
  by_cases good : indeg T i = k+2 ∨ 6 ≤ entries T Y i
  · have sx : [x] ⊆ X := by simpa
    obtain ⟨H,nh,bound,heads⟩ := available t h b (by simp : [x].Nodup) sx (by simp)
    simp only [List.length_cons,List.length_nil] at bound
    have hit (y) (hy : y ∈ H) : y ∈ Y ∧ D y x ∧ y ∈ U := by
      obtain ⟨yy,w,hw,arc⟩ := heads y hy
      obtain rfl := List.mem_singleton.mp hw
      exact ⟨yy,arc,(mu y).mpr ⟨closed _ xr y ⟨b.cross _ hx y yy,arc⟩,yy⟩⟩
    obtain ⟨P,B,np,nb,part,mp,mb⟩ := split_vertices H (fun y => T i y) nh
    have bu : B ⊆ U := fun j hj => (hit j ((mb j).mp hj).1).2.2
    let p := fun j => decide (entries T Y j = 0)
    have forced : (B.filter fun j => !p j).length ≤ entries (Forced D) U i := by
      apply List.Nodup.length_le_of_subset (nb.filter _)
      intro y by'
      obtain ⟨yb,nz⟩ := List.mem_filter.mp by'
      obtain ⟨hy,miss⟩ := (mb y).mp yb
      obtain ⟨yy,arc,yu⟩ := hit y hy
      have yi := (t.1.2 i y (fun eq => iy (eq.symm ▸ yy))).resolve_left miss
      simp [p] at nz
      exact List.mem_filter.mpr ⟨yu,decide_eq_true
        ⟨sub y i yi,fun back => no y yy arc (by omega) ⟨yi,back⟩ good⟩⟩
    have ex : (B.filter p).length ≤ e := exc B nb bu
    have count := (List.filter_append_perm p B).length_eq
    rw [List.length_append] at count
    refine ⟨P,np,fun j hj => (hit j ((mp j).mp hj).1).2.2,fun j hj => ((mp j).mp hj).2,?_⟩
    split <;> omega
  obtain ⟨P,B,np,nb,part,mp,mb⟩ := split_vertices U (fun y => T i y) nu
  have small : B.length ≤ entries T Y i := by
    apply nb.length_le_of_subset
    intro y hy
    obtain ⟨yu,miss⟩ := (mb y).mp hy
    have yy := ((mu y).mp yu).2
    exact List.mem_filter.mpr ⟨yy,decide_eq_true
      ((t.1.2 i y (fun eq => iy (eq.symm ▸ yy))).resolve_left miss)⟩
  refine ⟨P,np,fun j hj => ((mp j).mp hj).1,fun j hj => ((mp j).mp hj).2,?_⟩
  split <;> omega

theorem upper_z (t : Tournament T) (sub : Subgraph T D) (h : Strong D (2*k-1))
    (b : Bad k T X Y) (eq : X.length = 6) (big : k ≤ Y.length)
    (nr : R.Nodup) (nz : Z.Nodup) (zr : Z ⊆ R) (na : A.Nodup)
    (ma : ∀ i, i ∈ A ↔ i ∈ R ∧ i ∈ X)
    (nu : U.Nodup) (mu : ∀ i, i ∈ U ↔ i ∈ R ∧ i ∈ Y)
    (closed : ∀ i ∈ R, ∀ j, Flex T D i j → j ∈ R)
    (exc : ∀ L : List (Fin n), L.Nodup → L ⊆ U →
        (L.filter fun i => decide (entries T Y i = 0)).length ≤ e)
    (gx : G ⊆ X) (gr : G ⊆ R)
    (out : ∀ i ∈ Z, i ∉ X ∧ i ∉ Y) (beats : ∀ i ∈ Z, ∀ x ∈ X, T i x)
    (active : ∀ i ∈ Z, ∃ x ∈ G, D x i)
    (no : ∀ i ∈ Z, ∀ x ∈ G, D x i → ∀ y ∈ Y, D y x → 1 ≤ entries T Y y → Flex T D y i →
      ¬ (indeg T i = k+2 ∨ 6 ≤ entries T Y i)) :
    let p := (Z.filter fun i => decide (indeg T i ≠ k+2)).length
    2*((Z.map (entries T R)).sum + (A.length+1)*Z.length + (k-5-e)*(Z.length-p) +
      min (k-5-e) (U.length-5)*p) + Z.length*Z.length ≤
      2*(R.length*Z.length+(Z.map (entries (Forced D) U)).sum) + Z.length := by
  let g := k-5-e
  let l := min g (U.length-5)
  let f := fun i => if indeg T i = k+2 then g else l
  have row (i) (hi : i ∈ Z) : entries T R i + (A.length+1) + f i + entries (rev T) Z i ≤
      R.length + entries (Forced D) U i := by
    obtain ⟨x,hx,dx⟩ := active i hi
    obtain ⟨M,nm,mU,wins,len⟩ := active_wins t sub h b eq big nu mu closed exc i x
      (out i hi).2 (gx hx) (gr hx) (no i hi x hx dx)
    change f i ≤ _ at len
    have ay (j) (hj : j ∈ M) := ((mu j).mp (mU hj)).2
    let W := Z.filter fun j => decide (T i j)
    let P := R.filter fun j => decide (T j i)
    have nd : ((A ++ M) ++ W).Nodup := by
      have xa : (A ++ M).Nodup := List.nodup_append.mpr
        ⟨na,nm,fun j jx v va eq => b.disjoint t v (eq ▸ ((ma j).mp jx).2) (ay v va)⟩
      refine List.nodup_append.mpr ⟨xa,nz.filter _,?_⟩
      intro j hj v hv eq
      subst j
      obtain ⟨nx,ny⟩ := out v (List.mem_filter.mp hv).1
      exact (List.mem_append.mp hj).elim (fun a => nx ((ma v).mp a).2) (fun a => ny (ay v a))
    have win (j) (hj : j ∈ (A ++ M) ++ W) : j ∈ R ∧ T i j := by
      rcases List.mem_append.mp hj with xj|wj
      · rcases List.mem_append.mp xj with jx|ja
        · exact ⟨((ma j).mp jx).1,beats i hi j ((ma j).mp jx).2⟩
        exact ⟨((mu j).mp (mU ja)).1,wins j ja⟩
      obtain ⟨jz,e⟩ := List.mem_filter.mp wj
      exact ⟨zr jz,of_decide_eq_true e⟩
    have all : (i :: (((A ++ M) ++ W) ++ P)).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨nd,nr.filter _,?_⟩⟩
      · intro mem
        rcases List.mem_append.mp mem with z|p
        · exact t.1.1 i (win i z).2
        exact t.1.1 i (of_decide_eq_true (List.mem_filter.mp p).2)
      intro j hj v hv eq
      subst j
      exact t.2 i v (win v hj).2 (of_decide_eq_true (List.mem_filter.mp hv).2)
    have incl : i :: (((A ++ M) ++ W) ++ P) ⊆ R := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|e
      · exact zr hi
      exact (List.mem_append.mp e).elim (fun a => (win j a).1) (fun p => (List.mem_filter.mp p).1)
    have total := all.length_le_of_subset incl
    simp only [List.length_append,List.length_cons] at total
    change P.length + (A.length+1) + f i + W.length ≤ R.length + entries (Forced D) U i
    omega
  let q := fun i => decide (indeg T i ≠ k+2)
  have sum (S : List (Fin n)) (sz : S ⊆ Z) :
      (S.map (entries T R)).sum + (A.length+1)*S.length + g*(S.length-(S.filter q).length) +
      l*(S.filter q).length + (S.map (entries (rev T) Z)).sum ≤
        R.length*S.length + (S.map (entries (Forced D) U)).sum := by
    induction S with
    | nil => simp
    | cons i s ih =>
      have one := row i (sz (List.mem_cons_self ..))
      have recs := ih (fun _ m => sz (List.mem_cons_of_mem _ m))
      have le : (s.filter q).length ≤ s.length := List.length_filter_le _ _
      by_cases hi : indeg T i = k+2
      · have eq' : s.length+1 - (s.filter q).length = s.length - (s.filter q).length + 1 := by omega
        simp [f,hi] at one
        simp only [List.map_cons,List.sum_cons,List.length_cons,List.filter_cons,
          show q i = false by simp [q,hi],Bool.false_eq_true,ite_false,eq',Nat.mul_succ]
        omega
      simp [f,hi] at one
      simp only [List.map_cons,List.sum_cons,List.length_cons,List.filter_cons,
        show q i = true by simp [q,hi],ite_true,Nat.add_sub_add_right,Nat.mul_succ]
      omega
  have result := sum Z (fun _ m => m)
  have := internal_count (rev_tournament t) nz
  unfold q l g at result
  dsimp only
  omega

end Spanning
