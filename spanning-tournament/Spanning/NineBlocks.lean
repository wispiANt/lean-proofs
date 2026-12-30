module

public import Spanning.Triangle

@[expose] public section
namespace Spanning
open Classical
variable {T : Digraph 9} {s : List (Fin 9)} {X : Fin 9 → Prop}

private theorem opposite (cut : Sep T s X) : Sep (rev T) s (fun v => ¬ X v) := by
  intro a b ha hb na nb
  exact cut b a hb ha (Classical.byContradiction nb) na

/-- Four surviving source vertices would send four arcs to every sink vertex.
An internal sink arc would then violate regularity. -/
private theorem three_source (t : Tournament T)
    (reg : ∀ v, indeg T v = 4 ∧ indeg (rev T) v = 4)
    (hs : s.length < 4) (cut : Sep T s X) {a y : Fin 9}
    (ha : a ∉ s) (xa : X a) (hy : y ∉ s) (ny : ¬ X y) :
    ∃ b c, [a,b,c].Nodup ∧ ∀ v, v ∈ [a,b,c] ↔ v ∉ s ∧ X v := by
  obtain ⟨b,c,nd,hb,xb,hc,xc⟩ :=
    side_three t (fun v => Nat.le_of_eq (reg v).1.symm) hs cut ha xa
  obtain ⟨w,hw,nw,yw⟩ :=
    side_previous (rev_tournament t) (fun v => Nat.le_of_eq (reg v).2.symm) hs (opposite cut) hy ny
  have fwd : ∀ v, v ∈ [a,b,c] → v ∉ s ∧ X v := by
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl
    · exact ⟨ha,xa⟩
    · exact ⟨hb,xb⟩
    · exact ⟨hc,xc⟩
  refine ⟨b,c,nd,fun v => ⟨fwd v,?_⟩⟩
  rintro ⟨hv,xv⟩
  apply Classical.byContradiction
  intro miss
  have fresh : y ∉ v :: [a,b,c] := by
    intro mem
    rcases List.mem_cons.mp mem with rfl|e
    · exact ny xv
    · exact ny (fwd y e).2
  have distinct := List.nodup_cons.mpr ⟨fresh,List.nodup_cons.mpr ⟨miss,nd⟩⟩
  let P := (List.finRange 9).filter fun u => decide (T u w)
  have sub : y :: v :: [a,b,c] ⊆ P := by
    intro u hu
    refine List.mem_filter.mpr ⟨List.mem_finRange u,decide_eq_true ?_⟩
    rcases List.mem_cons.mp hu with rfl|e
    · exact yw
    rcases List.mem_cons.mp e with rfl|m
    · exact cut _ w hv hw xv nw
    · exact cut _ w (fwd u m).1 hw (fwd u m).2 nw
  have len : P.length = 4 := (indeg_eq_filter T w).symm.trans (reg w).1
  have le := distinct.length_le_of_subset sub
  simp [len] at le

private theorem failed_cut (t : Tournament T) (bad : ¬ Strong T 4) :
    ∃ (s : List (Fin 9)) (X : Fin 9 → Prop) (a y : Fin 9),
      s.Nodup ∧ s.length < 4 ∧ Sep T s X ∧ a ∉ s ∧ X a ∧ y ∉ s ∧ ¬ X y := by
  apply Classical.byContradiction
  intro fail
  apply bad
  refine strong_iff_cuts.mpr ⟨by decide,?_⟩
  intro s nd hs A y a hy ha ay na
  apply Classical.byContradiction
  intro no
  refine fail ⟨s,(fun v => ¬ A v),a,y,nd,hs,?_,ha,na,hy,fun f => f ay⟩
  intro u v hu hv nu nv
  have av := Classical.byContradiction nv
  have ne : u ≠ v := fun e => nu (e.symm ▸ av)
  exact (t.1.2 u v ne).resolve_right fun e => no ⟨v,u,hv,hu,av,nu,e⟩

/-- The only obstruction to 4-strength in a regular tournament of order nine
has three blocks of size three with every cross arc following a directed cycle. -/
theorem nine_blocks (t : Tournament T)
    (reg : ∀ v, indeg T v = 4 ∧ indeg (rev T) v = 4) (bad : ¬ Strong T 4) :
    ∃ A B C : List (Fin 9), A.Nodup ∧ B.Nodup ∧ C.Nodup ∧
      A.length = 3 ∧ B.length = 3 ∧ C.length = 3 ∧
      (∀ x ∈ A, ∀ y ∈ B, T x y) ∧ (∀ y ∈ B, ∀ z ∈ C, T y z) ∧
      (∀ z ∈ C, ∀ x ∈ A, T z x) := by
  obtain ⟨s,X,a,y,ns,hs,cut,ha,xa,hy,ny⟩ := failed_cut t bad
  obtain ⟨b,c,nd,src⟩ := three_source t reg hs cut ha xa hy ny
  obtain ⟨u,v,nd',snk⟩ := three_source (rev_tournament t)
    (fun w => ⟨(reg w).2,(reg w).1⟩) hs (opposite cut) hy ny ha (fun f => f xa)
  obtain ⟨len,ca,_,_⟩ := triangle_structure t (fun w => Nat.le_of_eq (reg w).1.symm) hs cut nd src
  obtain ⟨_,bc,_,_⟩ := triangle_structure (rev_tournament t) (fun w => Nat.le_of_eq (reg w).2.symm)
    hs (opposite cut) nd' snk
  refine ⟨[a,b,c],[y,u,v],s,nd,nd',ns,rfl,rfl,len,?_,fun w hw z hz => bc z hz w hw,ca⟩
  intro i hi j hj
  obtain ⟨si,xi⟩ := (src i).mp hi
  obtain ⟨sj,nj⟩ := (snk j).mp hj
  exact cut i j si sj xi nj

end Spanning
