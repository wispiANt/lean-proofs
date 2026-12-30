module

public import Spanning.CentreDouble
public import Spanning.EvenCount
public import Spanning.SafeFlip

@[expose] public section
namespace Spanning
open Classical
variable {n : Nat} {D T : Digraph n} {X Y : List (Fin n)}

/-- A failed single flip bounds the indegree of its head. At these orders
the bound suffices for every head with five internal losses. Count the
arcs on all flexible heads and their candidate exits to find a second
endpoint whose indegree remains high after reversing the path. -/
theorem even_centre (t : Tournament T) (sub : Subgraph T D) (h : Strong D 19)
    (f : Floor 10 5 T) (b : Bad 10 T X Y) (a : X.length = 5) (big : 18 ≤ Y.length) :
    ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ ¬ Bad 10 V X Y ∧
      ∀ P Q, Bad 10 V P Q → min P.length Q.length ≤ 5 → Bad 10 T P Q := by
  apply Classical.byContradiction
  intro stuck
  have newCut (x) (hx : x ∈ X) (y) (hy : y ∈ Y) (e : D y x) :
      ∃ U V, Bad 10 (flip T x y) U V ∧ min U.length V.length ≤ 5 ∧ y ∈ U ∧ x ∈ V := by
    obtain ⟨ft,fs,_⟩ := flip_spec t sub (x := x) (y := y) ⟨b.cross x hx y hy,e⟩
    apply Classical.byContradiction
    intro no
    apply stuck
    refine ⟨_,ft,fs,fun c => ft.2 x y (c.cross x hx y hy) (.inl ⟨rfl,rfl⟩),?_⟩
    intro U V c small
    refine ⟨c.nx,c.ny,c.lx,c.ly,c.size,?_⟩
    intro i hi j hj
    exact ((c.cross i hi j hj).resolve_left (fun eq =>
      no ⟨U,V,c,small,eq.1 ▸ hi,eq.2 ▸ hj⟩)).1
  obtain ⟨F,Z,nf,nz,split,mf,mz⟩ := split_vertices Y (fun y => ∃ x ∈ X, D y x) b.ny
  have fy : F ⊆ Y := fun y hy => ((mf y).mp hy).1
  have zy : Z ⊆ Y := fun z hz => ((mz z).mp hz).1
  have fz (y) (hy : y ∈ F) : y ∉ Z := fun hz => ((mz y).mp hz).2 ((mf y).mp hy).2
  have many : 10 ≤ F.length := by
    obtain ⟨H,nh,len,hit⟩ := available (k := 10) t h b b.nx (fun _ h => h) b.lx
    have le := nh.length_le_of_subset (l₂ := F) (fun i hi => (mf i).mpr (hit i hi))
    omega
  have low (y) (hy : y ∈ F) : entries T Y y ≤ 5 := by
    obtain ⟨yy,x,hx,e⟩ := (mf y).mp hy
    obtain ⟨U,V,c,small,yu,xv⟩ := newCut x hx y yy e
    apply Nat.le_of_not_gt
    intro high
    have old := safe_flip t b (by rwa [a]) hx yy (by omega) (by omega)
      (.inl (by omega)) c (by omega)
    exact t.2 x y (b.cross x hx y yy) (old.cross y yu x xv)
  obtain ⟨upper,G,ng,gf,lg,reg⟩ := clean_heads t nf fy many low
  obtain ⟨H,W,nh,nw,part,mh,mw⟩ := split_vertices Z (fun z => ∃ y ∈ G, D z y) nz
  have hz : H ⊆ Z := fun z zh => ((mh z).mp zh).1
  have wz : W ⊆ Z := fun z zw => ((mw z).mp zw).1
  have xg : (X ++ G).Nodup := List.nodup_append.mpr
    ⟨b.nx,ng,fun i ix j jg eq => b.disjoint t j (eq ▸ ix) (fy (gf jg))⟩
  have dis (i) (hi : i ∈ X ++ G) : i ∉ W := by
    rcases List.mem_append.mp hi with ix|ig
    · exact fun iw => b.disjoint t i ix (zy (wz iw))
    exact fun iw => fz i (gf ig) (wz iw)
  have lh : 4 ≤ H.length := by
    by_cases pos : 0 < W.length
    · have nd : ((X ++ G) ++ W).Nodup := List.nodup_append.mpr
        ⟨xg,nw,fun i hi j hj eq => dis i hi (eq.symm ▸ hj)⟩
      have bound := separated (k := 10) h nd (by rw [List.length_append]; omega) pos dis (by
        intro z zw i hi e
        rcases List.mem_append.mp hi with ix|ig
        · exact ((mz z).mp (wz zw)).2 ⟨i,ix,e⟩
        exact ((mw z).mp zw).2 ⟨i,ig,e⟩)
      rw [List.length_append] at bound
      have := b.size
      omega
    omega
  have fh : (F ++ H).Nodup := List.nodup_append.mpr
    ⟨nf,nh,fun i hi j hj eq => fz i hi (eq.symm ▸ hz hj)⟩
  have incl : F ++ H ⊆ Y := fun _ hi => (List.mem_append.mp hi).elim (fun h => fy h) (fun h => zy (hz h))
  obtain ⟨z,zh,dz⟩ := high_exit t b a fh incl many lh low
  obtain ⟨zz,y,yg,back⟩ := (mh z).mp zh
  obtain ⟨yy,x,hx,e⟩ := (mf y).mp (gf yg)
  have yz : T y z := by
    have ne : y ≠ z := fun eq => fz y (gf yg) (eq.symm ▸ zz)
    exact (t.1.2 y z ne).resolve_right fun e => fz z ((reg y yg).2 z (zy zz) e) zz
  obtain ⟨U,V,c,small,yu,xv⟩ := newCut x hx y yy e
  have us : U.length ≤ 5 := by
    let B := Y.filter fun i => decide (i ∈ V)
    have le : B.length ≤ V.length := List.Nodup.length_le_of_subset (b.ny.filter _)
      (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2)
    have bound : Y.length + entries (rev T) X x ≤ B.length + 10 :=
      (survive t b hx yy c yu xv).2.2
    omega
  obtain ⟨ft,_,tr,_⟩ := flip_spec t sub (x := x) (y := y) ⟨b.cross x hx y yy,e⟩
  have dy := centre_degree ft c us y yu
  have loss := tr.2.2.1
  have order : 32 ≤ n := by
    apply Nat.le_of_not_gt
    intro tiny
    have smaller : Bad 10 T (X.erase x) Y := by
      have l := List.length_erase_of_mem hx
      refine ⟨b.nx.erase _,b.ny,by omega,b.ly,by omega,?_⟩
      exact fun i hi => b.cross i (List.mem_of_mem_erase hi)
    have := (f _ _ smaller).1
    rw [List.length_erase_of_mem hx] at this
    omega
  exact stuck (centre_double t sub b f (by decide) a (by omega) hx yy (zy zz)
    (by rw [(reg y yg).1]) e yz back (by omega) dz)

end Spanning
