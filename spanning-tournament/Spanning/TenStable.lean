module

public import Spanning.Priority
public import Spanning.SevenLow
public import Spanning.DegreeFloor

@[expose] public section
namespace Spanning.Ten
open Classical
variable {n : Nat} {T W D : Digraph n} {X Y U V : List (Fin n)} {x y : Fin n}

theorem info (t : Tournament T) (deg : ∀ v, 10 ≤ indeg T v)
    (b : Bad 10 T X Y) (f : Floor 10 3 T) (lx : X.length = 3) :
    (∀ i ∈ X, indeg T i = 10 ∧ entries T X i = 1) ∧
    (∀ j, j ∉ X → j ∉ Y → ∀ i ∈ X, T j i) ∧
    (∀ j, j ∉ X → (∀ i ∈ X, T j i) ∨ (∀ i ∈ X, T i j)) := by
  obtain ⟨L,nl,sub,_,tri,low⟩ := seven_low t deg b (by rw [lx]; exact f) (by omega) (by omega)
  have all (i) (hi : i ∈ X) : i ∈ L := by
    apply Classical.byContradiction
    intro miss
    have inc : i :: L ⊆ X := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|q
      · exact hi
      · exact sub q
    have := (List.nodup_cons.mpr ⟨miss,nl⟩).length_le_of_subset inc
    rw [List.length_cons] at this
    specialize tri lx
    omega
  have sep (j) (jx : j ∉ X) (jy : j ∉ Y) (i) (hi : i ∈ X) : T j i :=
    (low i (all i hi)).2.2 j jx jy
  refine ⟨fun i hi => ⟨(low i (all i hi)).1,(low i (all i hi)).2.1⟩,sep,?_⟩
  intro j jx
  by_cases jy : j ∈ Y
  · exact .inr (fun i hi => b.cross i hi j jy)
  exact .inl (sep j jx jy)

private theorem mixed (t : Tournament T) (nx : X.Nodup) (lx : X.length = 3)
    (score : entries T X x = 1) : (∃ i ∈ X, T x i) ∧ (∃ j ∈ X, T j x) := by
  let P := X.filter fun i => decide (T i x)
  have sz : P.length = 1 := score
  obtain ⟨j,hj⟩ := List.exists_mem_of_length_pos (l := P) (by omega)
  refine ⟨?_,j,(List.mem_filter.mp hj).1,of_decide_eq_true (List.mem_filter.mp hj).2⟩
  apply Classical.byContradiction
  intro none
  have sub : X ⊆ x :: P := by
    intro i hi
    by_cases ne : i = x
    · exact List.mem_cons.mpr (.inl ne)
    have e := (t.1.2 i x ne).resolve_right (fun xi => none ⟨i,hi,xi⟩)
    exact List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨hi,decide_eq_true e⟩))
  have := nx.length_le_of_subset sub
  rw [List.length_cons] at this
  omega

def High (W : Digraph n) (X Y : List (Fin n)) (z : Fin n) : Prop :=
  z ∉ X ∧ z ∉ Y ∧ indeg W z = 11

/-- The only possible new crossing arcs are y→x and, for the cycle
move, x→z and z→y with z a high separator vertex. -/
def Changes (T W : Digraph n) (X Y : List (Fin n)) (x y : Fin n) : Prop :=
  ∀ i j, W i j → T i j ∨ (i = y ∧ j = x) ∨
    (i = x ∧ High W X Y j) ∨ (High W X Y i ∧ j = y)

theorem stable (hn : 36 ≤ n) (t : Tournament T) (tw : Tournament W)
    (b : Bad 10 T X Y) (lx : X.length = 3) (hx : x ∈ X) (hy : y ∈ Y)
    (low : ∀ i ∈ X, indeg T i = 10 ∧ entries T X i = 1)
    (sep : ∀ j, j ∉ X → j ∉ Y → ∀ i ∈ X, T j i)
    (dw : ∀ v, 10 ≤ indeg W v ∧ 10 ≤ indeg (rev W) v)
    (dx : indeg W x ≤ 11) (dy : indeg W y ≤ 11)
    (change : Changes T W X Y x y) (c : Bad 10 W U V)
    (small : min U.length V.length ≤ 3) : Bad 10 T U V := by
  have fw : Floor 10 3 W := floor_of_degree (k := 10) (l := 0) tw dw
  have floor := fw _ _ c
  have reject (v) (hv : v ∈ V) (smallDeg : indeg W v ≤ 11) : V.length ≠ 3 := by
    intro lv
    have := ((info (rev_tournament tw) (fun i => (dw i).2) c.dual fw.dual lv).1 v hv).1
    have := indeg_add_rev tw v
    omega
  have yx := b.dual.disjoint (rev_tournament t) y hy
  have xy := b.disjoint t x hx
  have same (i j) (ix : i ∈ X) (jx : j ∈ X) (e : T i j) : W i j := by
    have ne : i ≠ j := fun eq => t.1.1 j (eq ▸ e)
    apply (tw.1.2 i j ne).resolve_right
    intro ji
    rcases change _ _ ji with old|q|q|q
    · exact t.2 i j e old
    · exact yx (q.1 ▸ jx)
    · exact q.2.1 ix
    · exact q.1.1 jx
  obtain ⟨⟨i,ix,xi⟩,⟨j,jx,jx'⟩⟩ := mixed t b.nx lx (low x hx).2
  have wi := same x i hx ix xi
  have wj := same j x jx hx jx'
  refine ⟨c.nx,c.ny,c.lx,c.ly,c.size,?_⟩
  intro u hu v hv
  rcases change _ _ (c.cross u hu v hv) with old|⟨rfl,rfl⟩|⟨rfl,high⟩|⟨high,rfl⟩
  · exact old
  · exfalso
    have := reject _ hv dx
    have lu : U.length = 3 := by omega
    obtain ⟨du,_,uniform⟩ := info tw (fun w => (dw w).1) c fw lu
    have iu : i ∉ U := fun f => tw.2 _ _ wi (c.cross i f _ hv)
    have iy : W i u := by
      have ne : i ≠ u := fun e => iu (e.symm ▸ hu)
      apply (tw.1.2 i u ne).resolve_right
      intro e
      rcases change _ _ e with old|q|q|q
      · exact t.2 i u (b.cross i ix u hy) old
      · exact t.1.1 v (q.2 ▸ xi)
      · exact xy (q.1 ▸ hy)
      · exact q.1.2.1 hy
    have beats := (uniform i iu).resolve_right (fun f => tw.2 _ _ iy (f u hu))
    have sub : U ⊆ u :: X.filter (fun z => decide (T z v)) := by
      intro z zu
      by_cases zy : z = u
      · exact List.mem_cons.mpr (.inl zy)
      have lo := (du z zu).1
      have zv : T z v := by
        rcases change _ _ (c.cross z zu _ hv) with e|q|q|q
        · exact e
        · exact False.elim (zy q.1)
        · exact False.elim (q.2.1 hx)
        · have := q.1.2.2
          omega
      have iz : T i z := by
        rcases change _ _ (beats z zu) with e|q|q|q
        · exact e
        · exact False.elim (iu (q.1.symm ▸ hu))
        · have := q.2.2.2
          omega
        · exact False.elim (q.1.1 ix)
      have zx : z ∈ X := by
        apply Classical.byContradiction
        intro out
        have ny : z ∉ Y := fun e => t.2 _ _ zv (b.cross _ hx _ e)
        exact t.2 _ _ iz (sep z out ny i ix)
      exact List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨zx,decide_eq_true zv⟩))
    have count := c.nx.length_le_of_subset sub
    rw [List.length_cons] at count
    change U.length ≤ entries T X v + 1 at count
    have := (low v hx).2
    omega
  · exfalso
    have := reject _ hv (Nat.le_of_eq high.2.2)
    have lu : U.length = 3 := by omega
    obtain ⟨du,_,uniform⟩ := info tw (fun w => (dw w).1) c fw lu
    have only (z) (zu : z ∈ U) (zx : z ∈ X) : z = u := by
      rcases change _ _ (c.cross z zu _ hv) with e|q|q|q
      · exact False.elim (t.2 _ _ e (sep v high.1 high.2.1 z zx))
      · exact False.elim (yx (q.1 ▸ zx))
      · exact q.1
      · exact False.elim (q.1.1 zx)
    have iu : i ∉ U := fun h => t.1.1 u (only i h ix ▸ xi)
    have ju : j ∉ U := fun h => t.1.1 u (only j h jx ▸ jx')
    have loses := (uniform i iu).resolve_left (fun f => tw.2 _ _ wi (f u hu))
    have beats := (uniform j ju).resolve_right (fun f => tw.2 _ _ wj (f u hu))
    obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos (l := U.erase u)
      (by rw [List.length_erase_of_mem hu]; omega)
    obtain ⟨ne,zu⟩ := c.nx.mem_erase_iff.mp hz
    have zx : z ∉ X := fun e => ne (only z zu e)
    have lo := (du z zu).1
    have zi : T z i := by
      rcases change _ _ (loses z zu) with e|q|q|q
      · exact e
      · exact False.elim (iu (q.2.symm ▸ hu))
      · exact False.elim (ne q.1)
      · have := q.1.2.2
        omega
    have jz : T j z := by
      rcases change _ _ (beats z zu) with e|q|q|q
      · exact e
      · exact False.elim (yx (q.1 ▸ jx))
      · exact False.elim (ju (q.1.symm ▸ hu))
      · exact False.elim (q.1.1 jx)
    have ny : z ∉ Y := fun e => t.2 _ _ zi (b.cross _ ix _ e)
    exact t.2 _ _ jz (sep z zx ny j jx)
  · exfalso
    have := reject _ hv dy
    have lu : U.length = 3 := by omega
    have := ((info tw (fun w => (dw w).1) c fw lu).1 u hu).1
    have := high.2.2
    omega

end Spanning.Ten
