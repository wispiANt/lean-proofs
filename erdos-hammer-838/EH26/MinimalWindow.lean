module

public import EH26.MinimalFocus

/-! Restrict the painted index order to a convex copy inside a window. -/

@[expose] public section
namespace EH26.Frame.Min47
open Trajectory Gap45
variable {C : Type}

def copy (p : List Bool) (a : Index) : Index := ⟨p ++ a.path⟩

theorem reflects (p : List Bool) (x y : Index) :
    copy p x < copy p y ↔ x < y := by
  change Index.below (p++x.path) (p++y.path) ↔ _
  induction p <;> simp_all [Index.below]
  rfl

theorem convex (p : List Bool) (x y z : Index) (a : copy p x < z) (b : z < copy p y) :
    ∃ w, z = copy p w := by
  induction p generalizing z with
  | nil => exact ⟨z,rfl⟩
  | cons c p ih =>
    obtain ⟨_|⟨d,z⟩⟩ := z
    · change Index.below (c::_) [] at a
      change Index.below [] (c::_) at b
      simp [Index.below] at a b
      grind
    change Index.below (c::(p++x.path)) (d::z) at a
    change Index.below (d::z) (c::(p++y.path)) at b
    by_cases e : c = d
    · subst d
      simp only [Index.below,if_true] at a b
      obtain ⟨w,h⟩ := ih ⟨z⟩ a b
      exact ⟨w,congrArg (fun t : Index => Index.mk (c::t.path)) h⟩
    simp [Index.below,e,Ne.symm e] at a b
    grind

theorem restriction {c : Index → C} (h : Index.painted c) (p : List Bool) :
    Index.painted (c ∘ copy p) := by
  have inside (x y : Index) (l : x < y) (a : C) :
      ∃ z, x < z ∧ z < y ∧ (c ∘ copy p) z = a := by
    obtain ⟨z,u,v,e⟩ := h.1 _ _ ((reflects p _ _).mpr l) a
    obtain ⟨w,rfl⟩ := convex p x y z u v
    exact ⟨w,(reflects p _ _).mp u,(reflects p _ _).mp v,e⟩
  refine ⟨inside,?_⟩
  intro x a
  obtain ⟨y,z,l,r,_⟩ := h.2 x a
  obtain ⟨u,_,ux,e⟩ := inside _ _ l a
  obtain ⟨v,xv,_,f⟩ := inside _ _ r a
  exact ⟨u,v,ux,xv,e,f⟩

theorem on_copy (J : Window) :
    ∃ p, ∀ is, Increasing is → J.On (is.map (copy p)) := by
  obtain ⟨p,h⟩ := Index.cone J.a.path J.b.path J.lt
  refine ⟨p,fun is hi => ⟨List.pairwise_map.mpr ?_,?_⟩⟩
  · exact hi.imp fun {a b} t => (reflects p a b).mpr t
  · intro i m
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    exact h a.path

end EH26.Frame.Min47
