module

public import Spanning.SelectEdge
public import Spanning.Priority
public import Spanning.DegreeFloor
public import Spanning.MiddleDegree

@[expose] public section
namespace Spanning.Short.Fifty
open Classical
variable {n : Nat} {T D : Digraph n} {X Y : List (Fin n)}

def Balanced (T : Digraph n) : Prop := ∀ x, 24 ≤ indeg T x ∧ 24 ≤ indeg (rev T) x

theorem Balanced.dual (bal : Balanced T) : Balanced (rev T) :=
  fun x => (bal x).symm

/-- Every eleven-vertex source is regular internally and all exterior
vertices treat its members alike. -/
theorem uniform (order : n = 50) (t : Tournament T) (bal : Balanced T)
    (b : Bad 20 T X Y) (lx : X.length = 11) :
    (∀ x ∈ X, indeg T x = 24 ∧ entries (rev T) X x = 5) ∧
    ∀ z, z ∉ X → (∀ x ∈ X, T x z) ∨ (∀ x ∈ X, T z x) := by
  have ly := b.size
  let P (x) := X.filter fun i => decide (rev T i x)
  have nd (x) : (P x ++ Y).Nodup := by
    refine List.nodup_append.mpr ⟨b.nx.filter _,b.ny,?_⟩
    intro i hi j hj e
    exact b.disjoint t i (List.mem_filter.mp hi).1 (e.symm ▸ hj)
  let O (x) := (List.finRange n).filter fun i => decide (rev T i x)
  have sub (x) (hx : x ∈ X) : P x ++ Y ⊆ O x := by
    intro i hi
    refine List.mem_filter.mpr ⟨List.mem_finRange i,?_⟩
    rcases List.mem_append.mp hi with p|q
    · exact (List.mem_filter.mp p).2
    · exact decide_eq_true (b.cross x hx i q)
  have cap (x) (hx : x ∈ X) :
      entries (rev T) X x + Y.length ≤ indeg (rev T) x ∧ indeg (rev T) x ≤ 25 := by
    have := (nd x).length_le_of_subset (sub x hx)
    rw [List.length_append] at this
    have le := (bal x).1
    have eq := indeg_add_rev t x
    exact ⟨by rw [indeg_eq_filter]; exact this,by omega⟩
  have reg := (score_limit (g := 5) (rev_tournament t) b.nx
    (fun x hx => by have := cap x hx; omega)).2 lx
  constructor
  · intro x hx
    obtain ⟨le,ub⟩ := cap x hx
    have := reg x hx
    have := indeg_add_rev t x
    exact ⟨by omega,reg x hx⟩
  intro z zx
  by_cases zy : z ∈ Y
  · exact .inl (fun x hx => b.cross x hx z zy)
  right
  intro x hx
  have ne : z ≠ x := fun e => zx (e.symm ▸ hx)
  apply (t.1.2 z x ne).resolve_right
  intro e
  have fresh : z ∉ P x ++ Y := fun h =>
    (List.mem_append.mp h).elim (fun p => zx (List.mem_filter.mp p).1) zy
  have nd' := List.nodup_cons.mpr ⟨fresh,nd x⟩
  have sub' : z :: (P x ++ Y) ⊆ O x := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|p
    · exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true e⟩
    · exact sub x hx p
  have size := nd'.length_le_of_subset sub'
  rw [List.length_cons,List.length_append] at size
  have ub := (cap x hx).2
  rw [indeg_eq_filter] at ub
  have eq : (P x).length = 5 := reg x hx
  change (O x).length ≤ 25 at ub
  omega

/-- Twenty-six or more vertices cannot all have the lower degree. -/
theorem high_arc (order : n = 50) (t : Tournament T) (bal : Balanced T)
    (d : Semicomplete D) (h : Strong D 39) (b : Bad 20 T X Y) (lx : X.length = 11) :
    ∃ x ∈ X, ∃ y ∈ Y, D y x ∧ indeg T y = 25 := by
  have low := (uniform order t bal b lx).1
  have up (v) : indeg T v ≤ 25 := by
    have := indeg_add_rev t v
    have := (bal v).2
    omega
  obtain ⟨y,hy,deg⟩ : ∃ y ∈ Y, indeg T y = 25 := by
    apply Classical.byContradiction
    intro no
    let p (i) := decide (i ∈ X ++ Y)
    have cost (L : List (Fin n)) :
        (L.map (indeg T)).sum + (L.filter p).length ≤ 25*L.length := by
      induction L with
      | nil => simp
      | cons i l ih =>
        have le := up i
        by_cases e : p i = true
        · have small : indeg T i ≤ 24 := by
            rcases List.mem_append.mp (of_decide_eq_true e) with x|y
            · exact Nat.le_of_eq (low i x).1
            · have notEleven : indeg T i ≠ 25 := fun eq => no ⟨i,y,eq⟩
              omega
          simp [e]
          omega
        · simp [e]
          omega
    have inc : X ++ Y ⊆ (List.finRange n).filter p :=
      fun i hi => List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true hi⟩
    have many := (b.nd t).length_le_of_subset inc
    rw [List.length_append] at many
    have bound := cost (List.finRange n)
    have cnt := internal_count t (List.nodup_finRange n)
    have eq : entries T (List.finRange n) = indeg T :=
      funext fun v => (indeg_eq_filter T v).symm
    rw [eq,List.length_finRange] at cnt
    rw [List.length_finRange] at bound
    have := b.size
    have sq : n*n = 2500 := by rw [order]
    omega
  suffices exists_arc : ∃ x ∈ X, D y x by
    obtain ⟨x,hx,e⟩ := exists_arc
    exact ⟨x,hx,y,hy,e,deg⟩
  apply Classical.byContradiction
  intro no
  let P := (List.finRange n).filter fun i => decide (D y i)
  have big : 39 ≤ P.length := by
    have := strong_indeg (rev_strong h) d.1 y
    rw [indeg_eq_filter] at this
    exact this
  have nd : (y :: (X ++ P)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨b.nx,(List.nodup_finRange n).filter _,?_⟩⟩
    · have := b.dual.disjoint (rev_tournament t) y hy
      simp [P,this,d.1]
    intro i hi j hj e
    subst j
    exact no ⟨i,hi,of_decide_eq_true (List.mem_filter.mp hj).2⟩
  have := nd.length_le_of_subset (l₂ := List.finRange n) (fun i _ => List.mem_finRange i)
  rw [List.length_cons,List.length_append,List.length_finRange] at this
  omega


variable {n : Nat} {T D : Digraph n} {X Y U V : List (Fin n)} {x y : Fin n}

private theorem mixed (t : Tournament T) (nd : X.Nodup) (lx : X.length = 11)
    (_hx : x ∈ X) (score : entries (rev T) X x = 5) :
    (∃ i ∈ X, T x i) ∧ (∃ j ∈ X, T j x) := by
  let L := X.filter fun i => decide (rev T i x)
  have len : L.length = 5 := score
  obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos (l := L) (by omega)
  obtain ⟨ix,e⟩ := List.mem_filter.mp hi
  refine ⟨⟨i,ix,of_decide_eq_true e⟩,?_⟩
  apply Classical.byContradiction
  intro no
  have sub : X ⊆ x :: L := by
    intro j hj
    by_cases jx : j = x
    · exact List.mem_cons.mpr (.inl jx)
    have win := (t.1.2 j x jx).resolve_left (fun e => no ⟨j,hj,e⟩)
    exact List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨hj,decide_eq_true win⟩))
  have := nd.length_le_of_subset sub
  rw [List.length_cons] at this
  omega

/-- The old source is a module. Its relation with the end of the new
arc would distinguish the members of a new eleven-vertex module. -/
private theorem stable (order : n = 50) (t : Tournament T) (bal : Balanced T)
    (b : Bad 20 T X Y) (lx : X.length = 11) (hx : x ∈ X) (hy : y ∈ Y)
    (ft : Tournament (flip T x y)) (fb : Balanced (flip T x y))
    (tr : Transfer T (flip T x y) x y)
    (c : Bad 20 (flip T x y) U V) (small : min U.length V.length ≤ 11) :
    Bad 20 T U V := by
  refine ⟨c.nx,c.ny,c.lx,c.ly,c.size,?_⟩
  intro u hu v hv
  rcases c.cross u hu v hv with ⟨uy,vx⟩|e
  case inr => exact e.1
  exfalso
  subst u v
  obtain ⟨degree,old⟩ := uniform order t bal b lx
  obtain ⟨⟨i,ix,xi⟩,⟨j,jx,jx'⟩⟩ := mixed t b.nx lx hx (degree x hx).2
  have yx := b.dual.disjoint (rev_tournament t) y hy
  have xu := c.dual.disjoint (rev_tournament ft) x hv
  have iy : i ≠ y := fun eq => yx (eq ▸ ix)
  have ix' : i ≠ x := fun eq => t.1.1 x (eq ▸ xi)
  have jy : j ≠ y := fun eq => yx (eq ▸ jx)
  have fx : flip T x y x i := .inr ⟨xi,fun f => iy f.2⟩
  have fj : flip T x y j x := .inr ⟨jx',fun f => tr.1 f.2⟩
  have outside : i ∉ U := fun e => ft.2 x i fx (c.cross i e x hv)
  have floor : Floor 20 11 (flip T x y) := floor_of_degree (k := 20) (l := 4) ft fb
  have := floor _ _ c
  by_cases lu : U.length = 11
  · obtain ⟨scores,new⟩ := uniform order ft fb c lu
    obtain ⟨⟨z,zu,yz⟩,_⟩ := mixed ft c.nx lu hu (scores y hu).2
    have zx : z ∉ X := by
      intro inX
      have ne : z ≠ x := fun eq => xu (eq ▸ zu)
      exact ft.2 y z yz (.inr ⟨b.cross z inX y hy,fun f => ne f.1⟩)
    have zy : z ≠ y := fun eq => ft.1.1 y (eq ▸ yz)
    have iz : T i z := by
      have fy : flip T x y i y := .inr ⟨b.cross i ix y hy,fun f => ix' f.1⟩
      have arc := ((new i outside).resolve_left (fun e => ft.2 i y fy (e y hu))) z zu
      exact (arc.resolve_left (fun f => iy f.1)).1
    have tx : T z x := ((c.cross z zu x hv).resolve_left (fun f => zy f.1)).1
    exact t.2 z x tx (((old z zx).resolve_right (fun e => t.2 i z iz (e i ix))) x hx)
  have lv : V.length = 11 := by omega
  obtain ⟨scores,new⟩ := uniform order (rev_tournament ft) fb.dual c.dual lv
  have away (w) (wx : w ∈ X) (ne : w ≠ x) : w ∉ V := by
    intro wv
    have oldDeg := (degree w wx).1
    have fresh := (scores w wv).1
    have same := tr.2.2.2 w ne (fun eq => yx (eq ▸ wx))
    have := indeg_add_rev ft w
    omega
  obtain ⟨⟨z,zv,xz⟩,_⟩ := mixed (rev_tournament ft) c.ny lv hv (scores x hv).2
  have ne : z ≠ x := fun eq => ft.1.1 x (eq ▸ xz)
  have zx : z ∉ X := fun wx => away z wx ne zv
  have zi : T z i := by
    have arc := ((new i (away i ix ix')).resolve_left (fun e => ft.2 x i fx (e x hv))) z zv
    exact (Or.resolve_left arc (fun f => ix' f.2)).1
  have jz : T j z := by
    have jn : j ≠ x := fun eq => t.1.1 x (eq ▸ jx')
    have arc := ((new j (away j jx jn)).resolve_right (fun e => ft.2 j x fj (e x hv))) z zv
    exact (Or.resolve_left arc (fun f => jy f.1)).1
  exact t.2 z i zi (((old z zx).resolve_right (fun e => t.2 j z jz (e j jx))) i ix)

private theorem repair (order : n = 50) (d : Semicomplete D) (h : Strong D 39)
    (t : Tournament T) (sub : Subgraph T D) (bal : Balanced T)
    (b : Bad 20 T X Y) (lx : X.length = 11) :
    ∃ W : Digraph n, Tournament W ∧ Subgraph W D ∧ Balanced W ∧ ¬ Bad 20 W X Y ∧
      ∀ U V, Bad 20 W U V → min U.length V.length ≤ 11 → Bad 20 T U V := by
  obtain ⟨x,hx,y,hy,e,dy⟩ := high_arc order t bal d h b lx
  have dx := ((uniform order t bal b lx).1 x hx).1
  obtain ⟨ft,fs,tr,_⟩ := flip_spec t sub (x := x) (y := y) ⟨b.cross x hx y hy,e⟩
  have fb : Balanced (flip T x y) := by
    intro z
    have eq := indeg_add_rev ft z
    by_cases zx : z = x
    · subst z
      have := tr.2.1
      omega
    by_cases zy : z = y
    · subst z
      have := tr.2.2.1
      omega
    have := tr.2.2.2 z zx zy
    have := indeg_add_rev t z
    have := bal z
    omega
  exact ⟨_,ft,fs,fb,fun c => ft.2 x y (c.cross x hx y hy) (.inl ⟨rfl,rfl⟩),
    fun _ _ => stable order t bal b lx hx hy ft fb tr⟩

theorem twelve_floor (order : n = 50) (d : Semicomplete D) (h : Strong D 39) :
    ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ Balanced V ∧ Floor 20 12 V := by
  obtain ⟨T,m⟩ := exists_minimum d
  have bal : Balanced T :=
    extended_degree (k := 20) (l := 4) (by decide) (by omega) (by omega) d h m
  have f : Floor 20 11 T := floor_of_degree (k := 20) (l := 4) m.1 bal
  apply raise_floor_with (G := Balanced) bal m.1 m.2.1 f
  intro W A B tw sw bw _ b eq
  by_cases la : A.length = 11
  · exact repair order d h tw sw bw b la
  obtain ⟨V,tv,sv,bv,gone,keep⟩ := repair (D := rev D) order
    ⟨d.1,fun a b ne => (d.2 a b ne).symm⟩ (rev_strong h)
    (rev_tournament tw) (rev_subgraph sw) bw.dual b.dual (by omega)
  exact ⟨rev V,rev_tournament tv,rev_subgraph sv,bv.dual,fun c => gone c.dual,
    fun P Q c small => (keep Q P c.dual (by rwa [Nat.min_comm])).dual⟩

end Spanning.Short.Fifty
