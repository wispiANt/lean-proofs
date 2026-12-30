module

public import Spanning.Semidegree

@[expose] public section
namespace Spanning
open Classical

/-- The predecessors of y outside the separator also enter x. The vertices
y, w and z supply three additional predecessors, losing at most one to s. -/
theorem cut_gap {n : Nat} {T : Digraph n} {s : List (Fin n)} {A : Fin n → Prop}
    {x y z w : Fin n} (t : Tournament T) (hs : s.length < 2)
    (cut : ∀ a b, a ∉ s → b ∉ s → A a → ¬ A b → T b a)
    (hx : x ∉ s) (ax : A x) (hy : y ∉ s) (ay : ¬ A y)
    (hz : z ∉ s) (az : A z) (zx : T z x)
    (hw : w ∉ s) (aw : ¬ A w) (yw : T y w) :
    indeg T y + 2 ≤ indeg T x := by
  let pred (v : Fin n) := (List.finRange n).filter (fun a => decide (T a v))
  have mem (a v) : a ∈ pred v ↔ T a v := by simp [pred,List.mem_finRange]
  have nd : (pred y).Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_finRange n)
  have dist : (y :: w :: z :: pred y).Nodup := by
    have yz := cut z y hz hy az ay
    have yw' : y ≠ w := fun e => t.1.1 w (e ▸ yw)
    have yz' : y ≠ z := fun e => ay (e.symm ▸ az)
    have wz' : w ≠ z := fun e => aw (e.symm ▸ az)
    simp [List.nodup_cons,mem,nd,yw',yz',wz',t.1.1 y,t.2 y w yw,t.2 y z yz]
  have sub : (y :: w :: z :: pred y) ⊆ pred x ++ s := by
    intro a ha
    simp only [List.mem_cons,mem] at ha
    rw [List.mem_append,mem]
    rcases ha with rfl|rfl|rfl|e
    · exact .inl (cut x _ hx hy ax ay)
    · exact .inl (cut x _ hx hw ax aw)
    · exact .inl zx
    · by_cases ha : a ∈ s
      · exact .inr ha
      · have naa : ¬ A a := fun aa => t.2 y a (cut a y ha hy aa ay) e
        exact .inl (cut x a hx ha ax naa)
  have count := dist.length_le_of_subset sub
  simp only [List.length_cons,List.length_append] at count
  rw [indeg_eq_filter,indeg_eq_filter]
  change (pred y).length + 2 ≤ (pred x).length
  omega

end Spanning
