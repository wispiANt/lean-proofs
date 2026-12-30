module

public import Spanning.TenTriangle

@[expose] public section
namespace Spanning
namespace Uniform
open Classical
variable {n k : Nat} {T W D : Digraph n} {X Y U V : List (Fin n)} {x y z : Fin n}

private theorem out (W : Digraph n) (v : Fin n) {L : List (Fin n)}
    (nd : L.Nodup) (all : ∀ i ∈ L, W v i) : L.length ≤ indeg (rev W) v := by
  rw [indeg_eq_filter]
  exact nd.length_le_of_subset (fun i hi =>
    List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true (all i hi)⟩)

private def Extra (k : Nat) (W : Digraph n) (X Y : List (Fin n)) (x y z : Fin n) :=
  z ∉ X ∧ z ∉ Y ∧ W x z ∧ W z y ∧ indeg W z ≤ k+3

private def Change (k : Nat) (T W : Digraph n) (X Y : List (Fin n)) (x y z : Fin n) :=
  ∀ i j, W i j → T i j ∨ (i = y ∧ j = x) ∨
    (Extra k W X Y x y z ∧ ((i = x ∧ j = z) ∨ (i = z ∧ j = y)))

/-- The surviving part of X beats all of Y and loses to the entire old
separator. If the new source meets Y then X minus x misses the new sink,
leaving too few possible predecessors for any separator vertex there. -/
private theorem no_mix (t : Tournament T) (tw : Tournament W)
    (b : Bad k T X Y) (hx : x ∈ X) (hy : y ∈ Y)
    (uniform : ∀ j, j ∉ X → j ∉ Y → ∀ i ∈ X, T j i)
    (deg : ∀ i, k ≤ indeg W i) (change : Change k T W X Y x y z)
    (c : Bad k W U V) (short : U.length ≤ X.length)
    (u) (hu : u ∈ U) (uy : u ∈ Y) (v) (hv : v ∈ U) (vx : v ∉ X) (vy : v ∉ Y) :
    False := by
  have xy := b.disjoint t x hx
  have yx := b.dual.disjoint (rev_tournament t) y hy
  have avoid (i) (hi : i ∈ X.erase x) : i ∉ V := by
    obtain ⟨ne,ix⟩ := b.nx.mem_erase_iff.mp hi
    intro iv
    rcases change _ _ (c.cross _ hu _ iv) with e|e|⟨extra,e|e⟩
    · exact t.2 _ _ (b.cross i ix u uy) e
    · exact ne e.2
    · exact xy (e.1 ▸ uy)
    · exact extra.2.1 (e.1 ▸ uy)
  have nd : (X.erase x ++ V).Nodup := List.nodup_append.mpr
    ⟨b.nx.erase _,c.ny,fun i hi j hj eq => avoid i hi (eq.symm ▸ hj)⟩
  have bound := out W v nd (by
    intro i hi
    rcases List.mem_append.mp hi with e|e
    · obtain ⟨ne,ix⟩ := b.nx.mem_erase_iff.mp e
      apply (tw.1.2 v i (fun eq => vx (eq.symm ▸ ix))).resolve_right
      intro iv
      rcases change _ _ iv with a|a|⟨extra,a|a⟩
      · exact t.2 _ _ (uniform v vx vy i ix) a
      · exact yx (a.1 ▸ ix)
      · exact ne a.1
      · exact extra.1 (a.1 ▸ ix)
    · exact c.cross _ hv _ e)
  rw [List.length_append,List.length_erase_of_mem hx] at bound
  have := indeg_add_rev tw v
  have := deg v
  have := c.size
  have := v.isLt
  omega

/-- Moving one source vertex to the sink, or replacing it with a deleted
vertex in the sink, would violate the old floor. -/
theorem shrink (f : Floor k X.length T) (c : Bad k W U V)
    (short : U.length ≤ X.length) (large : 3 ≤ U.length)
    (i j : Fin n) (hi : i ∈ U) (hj : j ∉ V)
    (old : ∀ p ∈ U, p ≠ i → ∀ q ∈ V, T p q)
    (beat : ∀ p ∈ U, p ≠ i → T p j) : False := by
  have len := List.length_erase_of_mem hi
  have l := c.size
  have a : Bad k T (U.erase i) (j :: V) := by
    refine ⟨c.nx.erase _,List.nodup_cons.mpr ⟨hj,c.ny⟩,by omega,by simp,?_,?_⟩
    · rw [List.length_cons]; omega
    intro p hp q hq
    obtain ⟨ne,pu⟩ := c.nx.mem_erase_iff.mp hp
    rcases List.mem_cons.mp hq with rfl|qv
    · exact beat p pu ne
    · exact old p pu ne q qv
  have := (f _ _ a).1
  omega

private theorem stable (hk : 11 ≤ k) (hn : 3*k+1 ≤ n) (size : X.length ≤ 5)
    (t : Tournament T) (tw : Tournament W) (b : Bad k T X Y) (f : Floor k X.length T)
    (hx : x ∈ X) (hy : y ∈ Y) (uniform : ∀ j, j ∉ X → j ∉ Y → ∀ i ∈ X, T j i)
    (deg : ∀ i, k ≤ indeg W i ∧ k ≤ indeg (rev W) i)
    (dx : indeg W x ≤ k+3) (dy : indeg W y ≤ k+3) (yx : W y x)
    (change : Change k T W X Y x y z) (c : Bad k W U V)
    (small : min U.length V.length ≤ X.length) : Bad k T U V := by
  have large := ((floor_of_degree (k := k) (l := 0) tw deg) _ _ c).1
  have short (i) (hi : i ∈ V) (d : indeg W i ≤ k+3) : U.length ≤ X.length := by
    have := out (rev W) i c.nx (fun j hj => c.cross j hj i hi)
    change U.length ≤ indeg W i at this
    have := c.size
    omega
  have mix := no_mix t tw b hx hy uniform (fun i => (deg i).1) change c
  have xy := b.disjoint t x hx
  have ny := b.dual.disjoint (rev_tournament t) y hy
  refine ⟨c.nx,c.ny,c.lx,c.ly,c.size,?_⟩
  intro i hi j hj
  rcases change _ _ (c.cross i hi j hj) with old|⟨rfl,rfl⟩|⟨extra,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact old
  · exfalso
    have le := short j hj dx
    have old (p) (hp : p ∈ U) (ne : p ≠ i) (q) (hq : q ∈ V) : T p q := by
      rcases change _ _ (c.cross p hp q hq) with e|e|⟨ex,e|e⟩
      · exact e
      · exact False.elim (ne e.1)
      · exact False.elim (c.disjoint tw j (e.1 ▸ hp) hj)
      · exact False.elim (c.disjoint tw i hi (e.2 ▸ hq))
    apply shrink f c le large i i hi (c.disjoint tw i hi) old
    intro p hp ne
    have py : p ∉ Y := fun e => t.2 _ _ (b.cross j hx p e) (old p hp ne j hj)
    have px : p ∈ X := Classical.byContradiction (fun e => mix le i hi hy p hp e py)
    exact b.cross p px i hy
  · exfalso
    obtain ⟨jx,jy,_,zy,dz⟩ := extra
    have le := short j hj dz
    have yu : y ∉ U := fun e => tw.2 _ _ zy (c.cross y e j hj)
    have old (p) (hp : p ∈ U) (ne : p ≠ i) (q) (hq : q ∈ V) : T p q := by
      rcases change _ _ (c.cross p hp q hq) with e|e|⟨ex,e|e⟩
      · exact e
      · exact False.elim (yu (e.1 ▸ hp))
      · exact False.elim (ne e.1)
      · exact False.elim (c.disjoint tw j (e.1 ▸ hp) hj)
    have outside (p) (hp : p ∈ U) (ne : p ≠ i) : p ∉ X :=
      fun e => t.2 _ _ (uniform j jx jy p e) (old p hp ne j hj)
    by_cases meet : ∃ p ∈ U, p ∈ Y
    · obtain ⟨p,hp,py⟩ := meet
      have wins := out W i (c.nd tw |>.erase i) (by
        intro q hq
        obtain ⟨ne,qm⟩ := (c.nd tw).mem_erase_iff.mp hq
        rcases List.mem_append.mp qm with qu|qv
        · have qy : q ∈ Y := Classical.byContradiction
            (fun e => mix le p hp py q qu (outside q qu ne) e)
          apply (tw.1.2 i q (Ne.symm ne)).resolve_right
          intro qi
          rcases change _ _ qi with e|e|⟨_,e|e⟩
          · exact t.2 _ _ (b.cross i hx q qy) e
          · exact yu (e.1 ▸ qu)
          · exact ne e.1
          · exact jy (e.1 ▸ qy)
        · exact c.cross i hi q qv)
      rw [List.length_erase_of_mem (List.mem_append.mpr (.inl hi)),List.length_append] at wins
      have := indeg_add_rev tw i
      have := (deg i).1
      have := c.size
      omega
    exact shrink f c le large i i hi (c.disjoint tw i hi) old
      (fun p hp ne => uniform p (outside p hp ne) (fun e => meet ⟨p,hp,e⟩) i hx)
  · exfalso
    obtain ⟨ix,iy,xz,_,_⟩ := extra
    have le := short j hj dy
    have xu : x ∉ U := fun e => tw.2 _ _ yx (c.cross x e j hj)
    have xv : x ∉ V := fun e => tw.2 _ _ xz (c.cross i hi x e)
    have noY (p) (hp : p ∈ U) : p ∉ Y := fun e => mix le p hp e i hi ix iy
    obtain ⟨A,B,na,nb,len,ma,mb⟩ := split_vertices U (fun p => p ∉ X) c.nx
    have ai := (ma i).mpr ⟨hi,ix⟩
    have nd : (B ++ V).Nodup := List.nodup_append.mpr
      ⟨nb,c.ny,fun p hp q hq e => c.disjoint tw p ((mb p).mp hp).1 (e.symm ▸ hq)⟩
    have old (p) (hp : p ∈ A) (ne : p ≠ i) (q) (hq : q ∈ B ++ V) : T p q := by
      obtain ⟨pu,px⟩ := (ma p).mp hp
      rcases List.mem_append.mp hq with qb|qv
      · exact uniform p px (noY p pu) q (Classical.byContradiction ((mb q).mp qb).2)
      rcases change _ _ (c.cross p pu q qv) with e|e|⟨_,e|e⟩
      · exact e
      · exact False.elim (xv (e.2 ▸ qv))
      · exact False.elim (xu (e.1 ▸ pu))
      · exact False.elim (ne e.1)
    have sub : Bad k W A (B ++ V) := by
      have := c.size
      have := c.ly
      refine ⟨na,nd,List.length_pos_of_mem ai,by rw [List.length_append]; omega,
        by rw [List.length_append]; omega,?_⟩
      intro p hp q hq
      obtain ⟨pu,px⟩ := (ma p).mp hp
      rcases List.mem_append.mp hq with qb|qv
      · have qu := ((mb q).mp qb).1
        have qx := Classical.byContradiction ((mb q).mp qb).2
        apply (tw.1.2 p q (fun e => px (e.symm ▸ qx))).resolve_right
        intro qp
        rcases change _ _ qp with e|e|⟨_,e|e⟩
        · exact t.2 _ _ (uniform p px (noY p pu) q qx) e
        · exact ny (e.1 ▸ qx)
        · exact xu (e.1 ▸ qu)
        · exact ix (e.1 ▸ qx)
      exact c.cross _ pu _ qv
    have large' := ((floor_of_degree (k := k) (l := 0) tw deg) _ _ sub).1
    apply shrink f sub (by omega) large' i x ai _ old
    · intro p hp _
      exact uniform p ((ma p).mp hp).2 (noY p ((ma p).mp hp).1) x hx
    intro live
    exact (List.mem_append.mp live).elim (fun e => xu ((mb x).mp e).1) xv

end Uniform

theorem uniform_repair {n k : Nat} {T D : Digraph n} {X Y : List (Fin n)}
    (hk : 11 ≤ k) (hn : 3*k+1 ≤ n) (d : Semicomplete D) (h : Strong D (2*k-1))
    (m : Minimum T D) (f : Floor k X.length T) (b : Bad k T X Y)
    (size : X.length = 3 ∨ X.length = 5)
    (uniform : ∀ z, z ∉ X → z ∉ Y → ∀ x ∈ X, T z x)
    (low : ∀ x ∈ X, indeg T x = k + (X.length-3)/2)
    (move : ∃ x ∈ X, ∃ y ∈ Y, D y x ∧ (indeg T y = indeg T x + 1 ∨
      ∃ z, z ∉ X ∧ z ∉ Y ∧ Flex T D y z ∧ D x z)) :
    ∃ V : Digraph n, Minimum V D ∧ ¬ Bad k V X Y ∧
      ∀ P Q, Bad k V P Q → min P.length Q.length ≤ X.length → Bad k T P Q := by
  obtain ⟨x,hx,y,hy,e,choice⟩ := move
  have arc : Flex T D x y := ⟨b.cross x hx y hy,e⟩
  obtain ⟨t,s,tr,_⟩ := flip_spec m.1 m.2.1 arc
  have dx := low x hx
  have dy := transfer_bound m t s tr
  suffices ∃ W : Digraph n, ∃ z, Minimum W D ∧ W y x ∧ indeg W x ≤ k+3 ∧
      indeg W y ≤ k+3 ∧ Uniform.Change k T W X Y x y z by
    obtain ⟨W,z,mw,wy,lx,ly,changes⟩ := this
    have deg := minimum_semidegree (by omega) (by omega) d h mw
    exact ⟨W,mw,fun c => mw.1.2 x y (c.cross x hx y hy) wy,
      fun _ _ => Uniform.stable hk hn (by omega) m.1 mw.1 b f hx hy uniform deg lx ly wy changes⟩
  rcases choice with eq|⟨z,zx,zy,yz,xz⟩
  · have cost := transfer_potential tr
    have best : Minimum (flip T x y) D := by
      refine ⟨t,s,?_⟩
      intro U tu su
      have := m.2.2 U tu su
      omega
    have := tr.2.1
    have := tr.2.2.1
    refine ⟨_,x,best,.inl ⟨rfl,rfl⟩,by omega,by omega,?_⟩
    intro i j a
    exact a.elim (fun r => .inr (.inl r)) (fun r => .inl r.1)
  obtain ⟨tz,sz,rz,_⟩ := flip_spec m.1 m.2.1 yz
  have dz := transfer_bound m tz sz rz
  have back : Flex T D z x := ⟨uniform z zx zy x hx,xz⟩
  obtain ⟨W,mw,same,w,wx,wz,arcs⟩ := Ten.cycle_move m arc yz back
  have extra : Uniform.Extra k W X Y x y z := ⟨zx,zy,wx,wz,by rw [same]; omega⟩
  refine ⟨W,z,mw,w,by rw [same]; omega,by rw [same]; omega,?_⟩
  intro i j a
  rcases arcs i j a with old|q|q
  · exact .inl old
  · exact .inr (.inl q)
  · exact .inr (.inr ⟨extra,q⟩)

end Spanning
