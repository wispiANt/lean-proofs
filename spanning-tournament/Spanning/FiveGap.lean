module

public import Spanning.Separation

@[expose] public section
namespace Spanning
open Classical

/-- Two-edge paths outside the separator and entries from the separator
share one bound, given by the size of the separator. -/
theorem flex_gap {n : Nat} {T D : Digraph n} {s : List (Fin n)} {X : Fin n → Prop}
    {x y : Fin n} (m : Minimum T D) (cut : Sep T s X)
    (hx : x ∉ s) (xx : X x) (hy : y ∉ s) (yy : ¬ X y) (e : D y x)
    (L : List (Fin n)) (nd : L.Nodup) (short : ∀ v ∈ L, v ∉ s ∧ T x v ∧ T v y)
    (Z : List (Fin n)) (nz : Z.Nodup) (hit : ∀ z ∈ Z, z ∈ s ∧ T z y) :
    L.length + Z.length ≤ s.length ∧ (L.length = s.length → indeg T y = indeg T x + 1) := by
  have t := m.1
  have xy := cut x y hx hy xx yy
  have bound := reachable_bound m (x := x) (y := y)
    (.step (.refl (by simp)) ⟨xy,e⟩ (by simp))
  let pred (v : Fin n) := (List.finRange n).filter (fun u => decide (T u v))
  have mem (u v) : u ∈ pred v ↔ T u v := by simp [pred,List.mem_finRange]
  have len (v) : (pred v).length = indeg T v := (indeg_eq_filter T v).symm
  have np : (pred x).Nodup := (List.nodup_finRange n).filter _
  have dist : (x :: (L ++ pred x)).Nodup := by
    have xf : x ∉ L := fun h => t.1.1 x (short x h).2.1
    refine List.nodup_cons.mpr ⟨by simp [xf,mem,t.1.1 x],List.nodup_append.mpr ⟨nd,np,?_⟩⟩
    intro u hu v hv eq
    subst v
    exact t.2 x u (short u hu).2.1 ((mem u x).mp hv)
  let rest := s.filter fun u => decide (u ∉ Z)
  have sub : (x :: (L ++ pred x)) ⊆ pred y ++ rest := by
    intro c hc
    simp only [List.mem_cons,List.mem_append,mem] at hc
    rw [List.mem_append,mem]
    rcases hc with rfl|h|arc
    · exact .inl xy
    · exact .inl (short c h).2.2
    · by_cases h : c ∈ s
      · by_cases hz : c ∈ Z
        · exact .inl (hit c hz).2
        · exact .inr (List.mem_filter.mpr ⟨h,decide_eq_true hz⟩)
      · have xc : X c := Classical.byContradiction fun yc => t.2 x c (cut x c hx h xx yc) arc
        exact .inl (cut c y h hy xc yy)
  have count := dist.length_le_of_subset sub
  simp only [List.length_cons,List.length_append,len] at count
  have partition (r : List (Fin n)) :
      (r.filter fun u => decide (u ∈ Z)).length +
      (r.filter fun u => decide (u ∉ Z)).length = r.length := by
    induction r with
    | nil => rfl
    | cons u r ih =>
      by_cases h : u ∈ Z <;> simp only [List.filter_cons,h,not_true,not_false_eq_true,
        decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,List.length_cons] <;> omega
  have incl : Z ⊆ s.filter (fun u => decide (u ∈ Z)) :=
    fun u h => List.mem_filter.mpr ⟨(hit u h).1,decide_eq_true h⟩
  have small := nz.length_le_of_subset incl
  have part := partition s
  unfold rest at count
  omega

end Spanning
