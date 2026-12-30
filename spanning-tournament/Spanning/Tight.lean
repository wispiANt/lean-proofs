module

public import Spanning.Separation

@[expose] public section
namespace Spanning
open Classical

/-- With fewer than three deletions the flexible arc bound leaves no
slack after counting one internal win and one internal loss. -/
theorem tight_three {n : Nat} {T D : Digraph n} {s : List (Fin n)} {X : Fin n → Prop}
    {x y a b : Fin n} (m : Minimum T D) (hs : s.length < 3) (cut : Sep T s X)
    (hx : x ∉ s) (xx : X x) (hy : y ∉ s) (yy : ¬ X y) (e : D y x)
    (ha : a ∉ s) (xa : X a) (win : T x a)
    (hb : b ∉ s) (yb : ¬ X b) (loss : T b y) :
    indeg T y = indeg T x + 1 ∧ s.length = 2 ∧ (∀ z ∈ s, T z x ∧ T y z) ∧
      (∀ c, c ∉ s → X c → T x c → c = a) ∧ (∀ c, c ∉ s → ¬ X c → T c y → c = b) := by
  have t := m.1
  have xy := cut x y hx hy xx yy
  have bound := reachable_bound m (x := x) (y := y)
    (.step (.refl (by simp)) ⟨xy,e⟩ (by simp))
  let pred (v : Fin n) := (List.finRange n).filter (fun u => decide (T u v))
  have mem (u v) : u ∈ pred v ↔ T u v := by simp [pred,List.mem_finRange]
  have len (v) : (pred v).length = indeg T v := (indeg_eq_filter T v).symm
  have nd : (pred x).Nodup := (List.nodup_finRange n).filter _
  have dist : (x :: a :: b :: pred x).Nodup := by
    have xb := cut x b hx hb xx yb
    have xa' : x ≠ a := fun h => t.1.1 a (h ▸ win)
    have xb' : x ≠ b := fun h => yb (h ▸ xx)
    have ab' : a ≠ b := fun h => yb (h ▸ xa)
    simp [List.nodup_cons,mem,nd,xa',xb',ab',t.1.1 x,t.2 x a win,t.2 x b xb]
  have sub : (x :: a :: b :: pred x) ⊆ pred y ++ s := by
    intro c hc
    simp only [List.mem_cons,mem] at hc
    rw [List.mem_append,mem]
    rcases hc with rfl|rfl|rfl|arc
    · exact .inl xy
    · exact .inl (cut _ y ha hy xa yy)
    · exact .inl loss
    · by_cases h : c ∈ s
      · exact .inr h
      · have xc : X c := Classical.byContradiction fun yc => t.2 x c (cut x c hx h xx yc) arc
        exact .inl (cut c y h hy xc yy)
  have count := dist.length_le_of_subset sub
  simp only [List.length_cons,List.length_append,len] at count
  have back : ∀ c, T c y ∨ c ∈ s → c = x ∨ c = a ∨ c = b ∨ T c x := by
    intro c hc
    apply Classical.byContradiction
    intro fail
    have fresh : c ∉ x :: a :: b :: pred x := by simpa only [List.mem_cons,mem] using fail
    have more : (c :: x :: a :: b :: pred x) ⊆ pred y ++ s := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · rwa [List.mem_append,mem]
      · exact sub hz
    have ct := (List.nodup_cons.mpr ⟨fresh,dist⟩).length_le_of_subset more
    simp only [List.length_cons,List.length_append,len] at ct
    omega
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · intro z hz
    have zx : T z x := by
      have := back z (.inr hz)
      grind
    refine ⟨zx,?_⟩
    have zy : z ≠ y := fun eq => hy (eq ▸ hz)
    apply (t.1.2 z y zy).resolve_left
    intro arc
    have smaller : (x :: a :: b :: pred x) ⊆ pred y ++ s.erase z := by
      intro c hc
      rw [List.mem_append]
      by_cases eq : c = z
      · subst c
        exact .inl ((mem z y).mpr arc)
      · rw [List.mem_erase_of_ne eq]
        exact List.mem_append.mp (sub hc)
    have ct := dist.length_le_of_subset smaller
    simp only [List.length_cons,List.length_append,len,List.length_erase_of_mem hz] at ct
    omega
  · intro c hc xc arc
    have := back c (.inl (cut c y hc hy xc yy))
    have := t.1.1 x
    have := t.2 x c arc
    grind
  · intro c hc yc arc
    have := back c (.inl arc)
    have := t.2 x c (cut x c hx hc xx yc)
    grind

end Spanning
