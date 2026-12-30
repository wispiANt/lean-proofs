module

public import Spanning.EightSide

@[expose] public section
namespace Spanning.EightSide
open Classical
variable {n : Nat} {T D : Digraph n} {X Y U V : List (Fin n)} {x y : Fin n}

/-- A high score forces the new source to avoid the old source. -/
theorem outside (t : Tournament T) (b : Bad 17 T X Y) (f : Floor 17 8 T)
    (a : X.length = 8) (hx : x ∈ X) (hy : y ∈ Y)
    (q : 8 ≤ entries T Y y) (c : Bad 17 (flip T x y) U V)
    (hu : y ∈ U) (hv : x ∈ V) (small : U.length ≤ 8) :
    ∀ i ∈ X, i ∉ U := by
  intro i ix iu
  let A := X.filter (fun i => decide (i ∈ U))
  let B := Y.filter (fun i => decide (i ∈ V))
  have ft := (flip_spec (D := fun _ _ => True) t (fun _ _ _ => trivial)
    (x := x) (y := y) ⟨b.cross x hx y hy,trivial⟩).1
  have xu : x ∉ U := fun h => c.disjoint ft x h hv
  have yx := b.dual.disjoint (rev_tournament t) y hy
  have ma (i) : i ∈ A ↔ i ∈ X ∧ i ∈ U := by simp [A]
  have na : (x :: A).Nodup := List.nodup_cons.mpr
    ⟨fun h => xu ((ma x).mp h).2,b.nx.filter _⟩
  have ax : A.length < X.length := na.length_le_of_subset (by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|e
    · exact hx
    · exact ((ma i).mp e).1)
  have bound : B.length + entries T Y y + 1 ≤ Y.length :=
    (survive t b hx hy c hu hv).2.1
  have size' := c.size
  have pos := List.length_pos_of_mem ((ma i).mpr ⟨ix,iu⟩)
  have first : A.length + Y.length + V.length + 17 ≤ n + B.length := by
    apply overlap (U := U) b f c.ny
    · change 0 < A.length ∧ A.length < 8
      omega
    intro i ix iu j jv
    exact ((c.cross i iu j jv).resolve_left (fun e => yx (e.1 ▸ ix))).1
  omega

/-- When deleting nine vertices of Y is necessary the separator is
exhausted. Every nonsingleton replacement then certifies exceptionality. -/
theorem first (t : Tournament T) (b : Bad 17 T X Y) (f : Floor 17 8 T)
    (a : X.length = 8) (hx : x ∈ X) (hy : y ∈ Y)
    (q : 8 ≤ entries T Y y) (c : Bad 17 (flip T x y) U V)
    (hu : y ∈ U) (hv : x ∈ V) (small : U.length ≤ 8)
    (extra : 9 ≤ entries T Y y ∨ ∃ z ∈ Y, T y z ∧ z ∉ V)
    (ok : ¬ Exceptional T X Y x) : U.length = 1 := by
  have outside := outside t b f a hx hy q c hu hv small
  let P := X.erase x
  let Q := Y.filter fun v => decide (T v y)
  have mp (i) : i ∈ P ↔ i ≠ x ∧ i ∈ X := b.nx.mem_erase_iff
  have mq (i) : i ∈ Q ↔ i ∈ Y ∧ T i y := by simp [Q]
  have np : P.Nodup := b.nx.erase x
  have nq : Q.Nodup := b.ny.filter _
  have both : (P ++ Q).Nodup := List.nodup_append.mpr
    ⟨np,nq,fun i hi j hj eq =>
      b.disjoint t i ((mp i).mp hi).2 (eq.symm ▸ ((mq j).mp hj).1)⟩
  have noU (i) (iy : i ∈ Y) (ne : i ≠ y) : i ∉ U := by
    intro iu
    exact t.2 x i (b.cross x hx i iy) ((c.cross i iu x hv).resolve_left (fun h => ne h.1)).1
  have ft := (flip_spec (D := fun _ _ => True) t (fun _ _ _ => trivial)
    (x := x) (y := y) ⟨b.cross x hx y hy,trivial⟩).1
  have nd : ((P ++ Q) ++ (U ++ V)).Nodup := by
    refine List.nodup_append.mpr ⟨both,c.nd ft,?_⟩
    intro i hi j hj eq
    subst j
    have dis : i ∉ U ∧ i ≠ x ∧ T i y := by
      rcases List.mem_append.mp hi with pi|qi
      · obtain ⟨ne,ix⟩ := (mp i).mp pi
        exact ⟨outside i ix,ne,b.cross i ix y hy⟩
      · obtain ⟨iy,iy'⟩ := (mq i).mp qi
        exact ⟨noU i iy (fun e => t.1.1 y (e ▸ iy')),
          fun e => b.disjoint t x hx (e ▸ iy),iy'⟩
    have iv := (List.mem_append.mp hj).resolve_left dis.1
    exact t.2 i y dis.2.2 ((c.cross y hu i iv).resolve_left (fun e => dis.2.1 e.2)).1
  have lp : P.length = X.length - 1 := List.length_erase_of_mem hx
  have live (i) (ix : i ∉ X) (iy : i ∉ Y) : i ∈ U ∨ i ∈ V := by
    apply Classical.byContradiction
    intro no
    have ip : i ∉ P := fun h => ix ((mp i).mp h).2
    have iq : i ∉ Q := fun h => iy ((mq i).mp h).1
    have fresh : i ∉ (P ++ Q) ++ (U ++ V) := by simp only [List.mem_append,ip,iq,no]; simp
    have all := List.nodup_cons.mpr ⟨fresh,nd⟩
    have := c.size
    change 8 ≤ Q.length at q
    rcases extra with more|⟨z,zy,yz,zv⟩
    · have count := all.length_le_of_subset (l₂ := List.finRange n) (fun i _ => List.mem_finRange i)
      change 9 ≤ Q.length at more
      simp only [List.length_cons,List.length_append,List.length_finRange] at count
      omega
    have zn : z ∉ i :: ((P ++ Q) ++ (U ++ V)) := by
      intro mem
      simp only [List.mem_cons,List.mem_append] at mem
      rcases mem with eq|(zp|zq)|(zu|zv')
      · exact iy (eq ▸ zy)
      · exact b.disjoint t z ((mp z).mp zp).2 zy
      · exact t.2 y z yz ((mq z).mp zq).2
      · exact noU z zy (fun e => t.1.1 y (e ▸ yz)) zu
      exact zv zv'
    have count := (List.nodup_cons.mpr ⟨zn,all⟩).length_le_of_subset
      (l₂ := List.finRange n) (fun i _ => List.mem_finRange i)
    simp only [List.length_cons,List.length_append,List.length_finRange] at count
    omega
  let H := U.erase y
  have mh (i) : i ∈ H ↔ i ≠ y ∧ i ∈ U := c.nx.mem_erase_iff
  have nh : H.Nodup := c.nx.erase _
  have lh : H.length = U.length-1 := List.length_erase_of_mem hu
  have old (i) (hi : i ∈ H) (j) (hj : j ∈ V) : T i j :=
    ((c.cross i ((mh i).mp hi).2 j hj).resolve_left (fun e => ((mh i).mp hi).1 e.1)).1
  have out (i) (hi : i ∈ H) : i ∉ X ∧ i ∉ Y := by
    obtain ⟨ne,iu⟩ := (mh i).mp hi
    exact ⟨fun ix => outside i ix iu,fun iy => noU i iy ne iu⟩
  have := c.lx
  apply Classical.byContradiction
  intro notOne
  have pos : 0 < H.length := by omega
  apply ok
  refine ⟨H,pos,?_,?_⟩
  · intro i hi
    refine ⟨(out i hi).1,(out i hi).2,old i hi x hv,?_⟩
    intro j jx jy jh
    exact old i hi j ((live j jx jy).resolve_left fun ju =>
      jh ((mh j).mpr ⟨fun e => jy (e.symm ▸ hy),ju⟩))
  intro j jx ne
  apply Classical.byContradiction
  intro miss
  have jv : j ∉ V := fun e => t.2 j y (b.cross j jx y hy)
    ((c.cross y hu j e).resolve_left (fun h => ne h.2)).1
  have bad : Bad 17 T H (j :: V) := by
    refine ⟨nh,List.nodup_cons.mpr ⟨jv,c.ny⟩,pos,by simp,?_,?_⟩
    · have := c.size
      rw [List.length_cons]
      omega
    intro i hi l hl
    rcases List.mem_cons.mp hl with rfl|lv
    · exact (t.1.2 i _ (fun e => (out i hi).1 (e.symm ▸ jx))).resolve_right
        fun e => miss ⟨i,hi,e⟩
    exact old i hi l lv
  have := (f _ _ bad).1
  omega

end Spanning.EightSide
