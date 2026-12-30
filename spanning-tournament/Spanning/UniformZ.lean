module

public import Spanning.UniformRows

@[expose] public section
namespace Spanning
open Classical

/-- Each active separator vertex beats the source and every available
head for its chosen source vertex, except for forced incoming arcs.
Count these wins together with the wins inside the separator. -/
theorem uniform_z {n k : Nat} {D T : Digraph n} {R X Y Z U : List (Fin n)}
    (_hk : 11 ≤ k) (t : Tournament T) (sub : Subgraph T D) (h : Strong D (2*k-1))
    (b : Bad k T X Y) (big : k ≤ Y.length) (nr : R.Nodup) (nz : Z.Nodup)
    (xr : X ⊆ R) (zr : Z ⊆ R) (mu : ∀ i, i ∈ U ↔ i ∈ R ∧ i ∈ Y)
    (closed : ∀ i ∈ R, ∀ j, Flex T D i j → j ∈ R)
    (out : ∀ i ∈ Z, i ∉ X ∧ i ∉ Y) (beats : ∀ i ∈ Z, ∀ x ∈ X, T i x)
    (active : ∀ i ∈ Z, ∃ x ∈ X, D x i)
    (no : ∀ i ∈ Z, ∀ x ∈ X, D x i → ∀ y ∈ Y, D y x → ¬ Flex T D y i) :
    2*((Z.map (entries T R)).sum + (k+2)*Z.length) + Z.length*Z.length ≤
      2*(R.length*Z.length+(Z.map (entries (Forced D) U)).sum) + Z.length := by
  have row (i) (hi : i ∈ Z) : entries T R i + (k+2) + entries (rev T) Z i ≤
      R.length + entries (Forced D) U i := by
    obtain ⟨x,hx,dx⟩ := active i hi
    have sx : [x] ⊆ X := by simpa
    obtain ⟨H,nh,bound,heads⟩ := available t h b (by simp : [x].Nodup) sx (by simp)
    simp only [List.length_cons,List.length_nil] at bound
    have hit (y) (hy : y ∈ H) : y ∈ Y ∧ D y x ∧ y ∈ R := by
      obtain ⟨yy,w,hw,e⟩ := heads y hy
      obtain rfl := List.mem_singleton.mp hw
      exact ⟨yy,e,closed _ (xr hx) y ⟨b.cross _ hx y yy,e⟩⟩
    obtain ⟨A,B,na,nb,part,ma,mb⟩ := split_vertices H (fun y => T i y) nh
    have forced : B.length ≤ entries (Forced D) U i := by
      apply nb.length_le_of_subset
      intro y by'
      obtain ⟨hy,miss⟩ := (mb y).mp by'
      obtain ⟨yy,e,yr⟩ := hit y hy
      have yi := (t.1.2 i y (fun eq => (out i hi).2 (eq.symm ▸ yy))).resolve_left miss
      exact List.mem_filter.mpr ⟨(mu y).mpr ⟨yr,yy⟩,
        decide_eq_true ⟨sub y i yi,fun back => no i hi x hx dx y yy e ⟨yi,back⟩⟩⟩
    let W := Z.filter fun j => decide (T i j)
    let P := R.filter fun j => decide (T j i)
    have ay (j) (hj : j ∈ A) := (hit j ((ma j).mp hj).1).1
    have nd : ((X ++ A) ++ W).Nodup := by
      have xa : (X ++ A).Nodup := List.nodup_append.mpr
        ⟨b.nx,na,fun j jx v va eq => b.disjoint t v (eq ▸ jx) (ay v va)⟩
      refine List.nodup_append.mpr ⟨xa,nz.filter _,?_⟩
      intro j hj v hv eq
      subst j
      obtain ⟨nx,ny⟩ := out v (List.mem_filter.mp hv).1
      exact (List.mem_append.mp hj).elim nx (fun a => ny (ay v a))
    have win (j) (hj : j ∈ (X ++ A) ++ W) : j ∈ R ∧ T i j := by
      rcases List.mem_append.mp hj with xj|wj
      · rcases List.mem_append.mp xj with jx|ja
        · exact ⟨xr jx,beats i hi j jx⟩
        obtain ⟨jh,e⟩ := (ma j).mp ja
        exact ⟨(hit j jh).2.2,e⟩
      obtain ⟨jz,e⟩ := List.mem_filter.mp wj
      exact ⟨zr jz,of_decide_eq_true e⟩
    have all : (i :: (((X ++ A) ++ W) ++ P)).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨nd,nr.filter _,?_⟩⟩
      · intro mem
        rcases List.mem_append.mp mem with z|p
        · exact t.1.1 i (win i z).2
        exact t.1.1 i (of_decide_eq_true (List.mem_filter.mp p).2)
      intro j hj v hv eq
      subst j
      exact t.2 i v (win v hj).2 (of_decide_eq_true (List.mem_filter.mp hv).2)
    have incl : i :: (((X ++ A) ++ W) ++ P) ⊆ R := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|e
      · exact zr hi
      exact (List.mem_append.mp e).elim (fun a => (win j a).1) (fun p => (List.mem_filter.mp p).1)
    have total := all.length_le_of_subset incl
    simp only [List.length_append,List.length_cons] at total
    change P.length + (k+2) + W.length ≤ R.length + entries (Forced D) U i
    have := b.lx
    omega
  have sum (S : List (Fin n)) (sz : S ⊆ Z) :
      (S.map (entries T R)).sum + (k+2)*S.length + (S.map (entries (rev T) Z)).sum ≤
        R.length*S.length + (S.map (entries (Forced D) U)).sum := by
    induction S with
    | nil => simp
    | cons i s ih =>
      have := row i (sz (List.mem_cons_self ..))
      have := ih (fun _ m => sz (List.mem_cons_of_mem _ m))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  have := sum Z (fun _ m => m)
  have := internal_count (rev_tournament t) nz
  omega

end Spanning
