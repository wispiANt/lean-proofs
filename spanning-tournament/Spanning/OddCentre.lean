module

public import Spanning.OddDouble
public import Spanning.OddRegular
public import Spanning.SafeFlip

@[expose] public section
namespace Spanning
open Classical
variable {n : Nat} {D T : Digraph n} {X Y : List (Fin n)}

/-- If no single flip works, the flexible heads form a regular tournament
and dominate the remaining sink and the separator. A host arc back from
the remaining sink then permits a two-edge reversal. -/
theorem odd_centre (t : Tournament T) (sub : Subgraph T D) (h : Strong D 17)
    (f : Floor 9 5 T) (b : Bad 9 T X Y) (a : X.length = 5) (big : 10 ≤ Y.length) :
    ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ ¬ Bad 9 V X Y ∧
      ∀ P Q, Bad 9 V P Q → min P.length Q.length ≤ 5 → Bad 9 T P Q := by
  apply Classical.byContradiction
  intro stuck
  have newCut (x) (hx : x ∈ X) (y) (hy : y ∈ Y) (e : D y x) :
      ∃ U V, Bad 9 (flip T x y) U V ∧ min U.length V.length ≤ 5 ∧ y ∈ U ∧ x ∈ V := by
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
  have many : 9 ≤ F.length := by
    obtain ⟨H,nh,len,hit⟩ := available (k := 9) t h b b.nx (fun _ h => h) b.lx
    have le := nh.length_le_of_subset (l₂ := F) (fun i hi => (mf i).mpr (hit i hi))
    omega
  have low (y) (hy : y ∈ F) : entries T Y y ≤ 4 := by
    obtain ⟨yy,x,hx,e⟩ := (mf y).mp hy
    obtain ⟨U,V,c,small,yu,xv⟩ := newCut x hx y yy e
    apply Nat.le_of_not_gt
    intro high
    have old := safe_flip t b (by rwa [a]) hx yy (by omega) (by omega)
      (.inl (by omega)) c (by omega)
    exact t.2 x y (b.cross x hx y yy) (old.cross y yu x xv)
  obtain ⟨size,reg⟩ := odd_regular t nf fy many low
  have forward (y) (hy : y ∈ F) (z) (hz : z ∈ Z) : T y z := by
    have ne : y ≠ z := fun eq => fz y hy (eq.symm ▸ hz)
    exact (t.1.2 y z ne).resolve_right (fun e => fz z ((reg y hy).2 z (zy hz) e) hz)
  have propagate (i) (ix : i ∉ X) (iy : i ∉ Y) (x) (hx : x ∈ X)
      (y) (hy : y ∈ F) (e : D y x) (arc : T i y) :
      T i x ∧ ∀ z ∈ Y, T y z → T i z := by
    obtain ⟨U,V,c,small,yu,xv⟩ := newCut x hx y (fy hy) e
    obtain ⟨out,inside⟩ := odd_overlap t b f a big hx (fy hy) (reg y hy).1 c yu xv small
    have edge (v) (hv : v ∈ V) : T i v :=
      ((c.cross i (inside i ix iy arc) v hv).resolve_left (fun eq => iy (eq.1.symm ▸ fy hy))).1
    exact ⟨edge x xv,fun z hz yz => edge z (out z hz yz)⟩
  have none (i) (ix : i ∉ X) (iy : i ∉ Y) (y) (hy : y ∈ F) (arc : T i y) : False := by
    have all := odd_spread t b.ny fy reg (T i) ⟨y,hy,arc⟩ (by
      intro j hj ij
      obtain ⟨_,x,hx,e⟩ := (mf j).mp hj
      exact (propagate i ix iy x hx j hj e ij).2)
    have singleton : Bad 9 T [i] (X ++ Y) := by
      refine ⟨by simp,b.nd t,by simp,by rw [List.length_append]; omega,?_,?_⟩
      · have := b.size
        simp only [List.length_cons,List.length_nil,List.length_append]
        omega
      intro u hu v hv
      obtain rfl := List.mem_singleton.mp hu
      rcases List.mem_append.mp hv with vx|vy
      · obtain ⟨H,_,len,hit⟩ := available (k := 9) t h b (L := [v]) (by simp)
          (by simpa using vx) (by simp)
        simp only [List.length_cons,List.length_nil] at len
        obtain ⟨j,hj⟩ := List.exists_mem_of_length_pos (l := H) (by omega)
        obtain ⟨jy,w,hw,e⟩ := hit j hj
        obtain rfl := List.mem_singleton.mp hw
        exact (propagate _ ix iy _ vx _ ((mf j).mpr ⟨jy,_,vx,e⟩) e (all j jy)).1
      exact all v vy
    have := (f _ _ singleton).1
    simp at this
  have xf : (X ++ F).Nodup := List.nodup_append.mpr
    ⟨b.nx,nf,fun i ix j jf eq => b.disjoint t j (eq ▸ ix) (fy jf)⟩
  have dis (v) (hv : v ∈ X ++ F) : v ∉ Z := by
    rcases List.mem_append.mp hv with vx|vf
    · exact fun vz => b.disjoint t v vx (zy vz)
    exact fz v vf
  have ext : ∃ z ∈ Z, ∃ y ∈ F, D z y := by
    apply Classical.byContradiction
    intro no
    have nd : ((X ++ F) ++ Z).Nodup := List.nodup_append.mpr
      ⟨xf,nz,fun i hi j hj eq => dis i hi (eq.symm ▸ hj)⟩
    have bound := separated (k := 9) h nd (by rw [List.length_append]; omega) (by omega) dis
      (by
        intro z hz v hv e
        rcases List.mem_append.mp hv with vx|vf
        · exact ((mz z).mp hz).2 ⟨v,vx,e⟩
        exact no ⟨z,hz,v,vf,e⟩)
    rw [List.length_append] at bound
    have := b.size
    omega
  obtain ⟨z,hz,y,hy,back⟩ := ext
  obtain ⟨yy,x,hx,e⟩ := (mf y).mp hy
  have dy : indeg T y ≤ 9 := by
    let P := (List.finRange n).filter fun i => decide (T i y)
    let Q := Y.filter fun i => decide (T i y)
    have nd : P.Nodup := (List.nodup_finRange n).filter _
    have incl : P ⊆ X ++ Q := by
      intro i hi
      have iy := of_decide_eq_true (List.mem_filter.mp hi).2
      apply List.mem_append.mpr
      by_cases ix : i ∈ X
      · exact .inl ix
      have iy' : i ∈ Y := Classical.byContradiction fun notY => none i ix notY y hy iy
      exact .inr (List.mem_filter.mpr ⟨iy',decide_eq_true iy⟩)
    have count := nd.length_le_of_subset incl
    rw [List.length_append,a] at count
    have q : Q.length = 4 := (reg y hy).1
    rw [indeg_eq_filter]
    change P.length ≤ 9
    omega
  have dz : 14 ≤ indeg T z := by
    have incl : X ++ F ⊆ (List.finRange n).filter (fun i => decide (T i z)) := by
      intro i hi
      refine List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true ?_⟩
      exact (List.mem_append.mp hi).elim (fun ix => b.cross i ix z (zy hz))
        (fun fi => forward i fi z hz)
    have count := xf.length_le_of_subset incl
    rw [List.length_append,a,size] at count
    rw [indeg_eq_filter]
    exact count
  have order : 23 ≤ n := by
    apply Nat.le_of_not_gt
    intro tiny
    have smaller : Bad 9 T (X.erase x) Y := by
      have l := List.length_erase_of_mem hx
      refine ⟨b.nx.erase _,b.ny,by omega,b.ly,by omega,?_⟩
      exact fun i hi => b.cross i (List.mem_of_mem_erase hi)
    have := (f _ _ smaller).1
    rw [List.length_erase_of_mem hx] at this
    omega
  exact stuck (odd_double t sub b f a big hx yy (zy hz) (reg y hy).1 e
    (forward y hy z hz) back dy dz order)

end Spanning
