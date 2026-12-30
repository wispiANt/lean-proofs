module

public import Spanning.Separation

@[expose] public section
namespace Spanning
open Classical

/-- Two separator vertices entering w would leave at most one separator
vertex to offset the three predecessors gained at w. -/
theorem one_loss {n : Nat} {T D : Digraph n} {s : List (Fin n)} {X : Fin n → Prop}
    {x w a y : Fin n} (m : Minimum T D) (hs : s.length < 4) (cut : Sep T s X)
    (hx : x ∉ s) (xx : X x) (hw : w ∉ s) (yw : ¬ X w) (e : D w x)
    (ha : a ∉ s) (xa : X a) (win : T x a)
    (hy : y ∉ s) (yy : ¬ X y) (loss : T y w) :
    ∀ i ∈ s, ∀ j ∈ s, T i w → T j w → i = j := by
  intro i hi j hj iw jw
  apply Classical.byContradiction
  intro ne
  have hj' := (List.mem_erase_of_ne (Ne.symm ne)).mpr hj
  have t := m.1
  have xw := cut x w hx hw xx yw
  have bound := reachable_bound m (x := x) (y := w)
    (.step (.refl (by simp)) ⟨xw,e⟩ (by simp))
  let pred (v : Fin n) := (List.finRange n).filter (fun u => decide (T u v))
  have mem (u v) : u ∈ pred v ↔ T u v := by simp [pred,List.mem_finRange]
  have len (v) : (pred v).length = indeg T v := (indeg_eq_filter T v).symm
  have nd : (pred x).Nodup := (List.nodup_finRange n).filter _
  have dist : (x :: a :: y :: pred x).Nodup := by
    have xy := cut x y hx hy xx yy
    have xa' : x ≠ a := fun h => t.1.1 a (h ▸ win)
    have xy' : x ≠ y := fun h => yy (h ▸ xx)
    have ay' : a ≠ y := fun h => yy (h ▸ xa)
    simp [List.nodup_cons,mem,nd,xa',xy',ay',t.1.1 x,t.2 x a win,t.2 x y xy]
  have sub : (x :: a :: y :: pred x) ⊆ pred w ++ (s.erase i).erase j := by
    intro c hc
    simp only [List.mem_cons,mem] at hc
    rw [List.mem_append,mem]
    rcases hc with rfl|rfl|rfl|arc
    · exact .inl xw
    · exact .inl (cut _ w ha hw xa yw)
    · exact .inl loss
    · by_cases h : c ∈ s
      · by_cases ci : c = i
        · exact .inl (ci.symm ▸ iw)
        by_cases cj : c = j
        · exact .inl (cj.symm ▸ jw)
        exact .inr ((List.mem_erase_of_ne cj).mpr ((List.mem_erase_of_ne ci).mpr h))
      · have xc : X c := Classical.byContradiction fun yc => t.2 x c (cut x c hx h xx yc) arc
        exact .inl (cut c w h hw xc yw)
  have count := dist.length_le_of_subset sub
  simp only [List.length_cons,List.length_append,len,List.length_erase_of_mem hj',
    List.length_erase_of_mem hi] at count
  omega

end Spanning
