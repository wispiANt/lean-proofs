module

public import Spanning.Separation

@[expose] public section
namespace Spanning
open Classical

/-- With fewer than four deletions the flexible arc bound leaves no
slack after counting one internal win and two internal losses. -/
theorem tight_four {n : Nat} {T D : Digraph n} {s : List (Fin n)} {X : Fin n → Prop}
    {x y a b c : Fin n} (m : Minimum T D) (hs : s.length < 4) (cut : Sep T s X)
    (hx : x ∉ s) (xx : X x) (hy : y ∉ s) (yy : ¬ X y) (e : D y x)
    (ha : a ∉ s) (xa : X a) (win : T x a)
    (hb : b ∉ s) (yb : ¬ X b) (loss : T b y)
    (hc : c ∉ s) (yc : ¬ X c) (loss' : T c y) (bc : b ≠ c) :
    indeg T y = indeg T x + 1 ∧ s.length = 3 ∧
      (∀ u, u ∉ s → X u → T x u → u = a) ∧ (∀ u, u ∉ s → ¬ X u → T u y → u = b ∨ u = c) := by
  have t := m.1
  have xy := cut x y hx hy xx yy
  have bound := reachable_bound m (x := x) (y := y)
    (.step (.refl (by simp)) ⟨xy,e⟩ (by simp))
  let pred (v : Fin n) := (List.finRange n).filter (fun u => decide (T u v))
  have mem (u v) : u ∈ pred v ↔ T u v := by simp [pred,List.mem_finRange]
  have len (v) : (pred v).length = indeg T v := (indeg_eq_filter T v).symm
  have nd : (pred x).Nodup := (List.nodup_finRange n).filter _
  have dist : (x :: a :: b :: c :: pred x).Nodup := by
    have xb := cut x b hx hb xx yb
    have xa' : x ≠ a := fun h => t.1.1 a (h ▸ win)
    have xb' : x ≠ b := fun h => yb (h ▸ xx)
    have ab' : a ≠ b := fun h => yb (h ▸ xa)
    have xc := cut x c hx hc xx yc
    have xc' : x ≠ c := fun h => yc (h ▸ xx)
    have ac' : a ≠ c := fun h => yc (h ▸ xa)
    simp [List.nodup_cons,mem,nd,xa',xb',ab',xc',ac',bc,t.1.1 x,t.2 x a win,t.2 x b xb,t.2 x c xc]
  have sub : (x :: a :: b :: c :: pred x) ⊆ pred y ++ s := by
    intro u hu
    simp only [List.mem_cons,mem] at hu
    rw [List.mem_append,mem]
    rcases hu with rfl|rfl|rfl|rfl|arc
    · exact .inl xy
    · exact .inl (cut _ y ha hy xa yy)
    · exact .inl loss
    · exact .inl loss'
    · by_cases h : u ∈ s
      · exact .inr h
      · have xu : X u := Classical.byContradiction fun yu => t.2 x u (cut x u hx h xx yu) arc
        exact .inl (cut u y h hy xu yy)
  have count := dist.length_le_of_subset sub
  simp only [List.length_cons,List.length_append,len] at count
  have back : ∀ u, T u y ∨ u ∈ s → u = x ∨ u = a ∨ u = b ∨ u = c ∨ T u x := by
    intro u hu
    apply Classical.byContradiction
    intro fail
    have fresh : u ∉ x :: a :: b :: c :: pred x := by simpa only [List.mem_cons,mem] using fail
    have more : (u :: x :: a :: b :: c :: pred x) ⊆ pred y ++ s := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · rwa [List.mem_append,mem]
      · exact sub hz
    have ct := (List.nodup_cons.mpr ⟨fresh,dist⟩).length_le_of_subset more
    simp only [List.length_cons,List.length_append,len] at ct
    omega
  refine ⟨by omega,by omega,?_,?_⟩
  · intro u hu xu arc
    have := back u (.inl (cut u y hu hy xu yy))
    have := t.1.1 x
    have := t.2 x u arc
    grind
  · intro u hu yu arc
    have := back u (.inl arc)
    have := t.2 x u (cut x u hx hu xx yu)
    grind

end Spanning
